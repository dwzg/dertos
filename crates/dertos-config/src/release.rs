//! What the build adds to the images of a system so that a first stage
//! starts it: the list of the images, and the signature of the list
//! (ADR 0029).
//!
//! A signature is made with a private key, which is a file:
//!
//! ```toml
//! seed = "5ca1ab1e..."    # 32 bytes that nobody else knows, as 64 digits
//! name = "0123abcd..."    # 16 bytes that name the key, as 32 digits
//! tree = 5                # 5 to 9: the key signs 2^5 to 2^25 systems
//! next = 0                # the leaf of the tree that signs next
//! ```
//!
//! A leaf signs once: whoever sees two signatures of one leaf can sign
//! what he likes. So [`sign`] counts `next` up in the file before it gives
//! a signature out, and a key whose leaves are used up signs nothing more.
//! Whoever keeps a key keeps the file with it, and never an older copy.
//!
//! A key with `reused = true` signs with the same leaf every time, so that
//! a system that is built twice is the same twice. It protects nothing.
//! The key of the emulated boards is such a key, and is in the repository
//! for everyone to read.

use std::fmt::{self, Display, Formatter};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::Path;

use dertos_boot::{ENTRY, entry};
use dertos_model::lms::Signer;
use dertos_model::sha256::hash_of;
use serde::Deserialize;

/// The list of the images of a system of version `version`, each with
/// the address at which it is loaded. The first is the kernel.
///
/// Returns the reason if there is no such list.
// IMPLEMENTS: REQ-BOOT-003
pub fn list(version: u32, images: &[(u32, &[u8])]) -> Result<Vec<u8>, String> {
    let entries: Vec<[u8; ENTRY]> = images
        .iter()
        .map(|(start, image)| entry(*start, image))
        .collect();
    let list = dertos_boot::list(version, &entries);
    let list = list.ok_or("a system has more images than a list names")?;
    Ok(list.to_vec())
}

/// A key file as it is written.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Described {
    seed: String,
    name: String,
    tree: u32,
    next: u32,
    #[serde(default)]
    reused: bool,
}

/// A private key and the leaf that signs next.
struct Key {
    signer: Signer,
    next: u32,
    reused: bool,
}

/// The bytes that `digits` are in hexadecimal, if they are `N` bytes.
fn bytes<const N: usize>(digits: &str) -> Option<[u8; N]> {
    let digits = digits.as_bytes().as_chunks::<2>();
    let byte = |pair: &[u8; 2]| u8::from_str_radix(str::from_utf8(pair).ok()?, 16).ok();
    let bytes: Vec<u8> = digits.0.iter().map(byte).collect::<Option<_>>()?;
    if digits.1.is_empty() {
        bytes.try_into().ok()
    } else {
        None
    }
}

/// `bytes` in hexadecimal.
fn digits(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

impl Key {
    fn read(text: &str) -> Result<Self, String> {
        let described: Described = toml::from_str(text).map_err(|error| error.to_string())?;
        let seed = bytes(&described.seed).ok_or("`seed` is 32 bytes, in 64 digits")?;
        let name = bytes(&described.name).ok_or("`name` is 16 bytes, in 32 digits")?;
        if !(5..=9).contains(&described.tree) {
            return Err("`tree` is a number from 5 to 9".into());
        }
        Ok(Self {
            signer: Signer {
                seed,
                name,
                tree: described.tree,
            },
            next: described.next,
            reused: described.reused,
        })
    }

    /// The signature of `message` with the leaf that is next, which is
    /// then used up.
    fn sign(&mut self, message: &[u8]) -> Result<Vec<u8>, String> {
        let Signer { seed, name, .. } = &self.signer;
        let leaf = self.next;
        if leaf >= self.signer.leaves() {
            return Err("the key has signed with every leaf: it signs nothing more".into());
        }
        if !self.reused {
            self.next += 1;
        }
        // What makes two signatures of one message differ is derived, like
        // every value of the key, from the seed. A leaf signs once, so it
        // need not differ from one time to the next.
        let random = hash_of(&[name, &leaf.to_be_bytes(), &[0xFF, 0xFD, 0xFF], seed]);
        let mut signature = vec![0; self.signer.length()];
        self.signer.sign(leaf, &random, message, &mut signature);
        Ok(signature)
    }
}

impl Display for Key {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let Signer { seed, name, tree } = &self.signer;
        writeln!(
            f,
            "# A private key that signs DeRTOS systems. Keep it secret, and"
        )?;
        writeln!(
            f,
            "# never go back to an older copy: `next` must only ever count up."
        )?;
        writeln!(f, "seed = \"{}\"", digits(seed))?;
        writeln!(f, "name = \"{}\"", digits(name))?;
        writeln!(f, "tree = {tree}")?;
        writeln!(f, "next = {}", self.next)?;
        if self.reused {
            writeln!(f, "reused = true")?;
        }
        Ok(())
    }
}

/// The public key of the private key that `text` is, which a first stage
/// is built with, and the length of the signatures that it checks.
///
/// Returns the reason if `text` is not a key.
pub fn public(text: &str) -> Result<([u8; 56], usize), String> {
    let key = Key::read(text)?;
    Ok((key.signer.key(), key.signer.length()))
}

/// A new key file: a private key for a tree of type `tree`, made of
/// `secret`, which must be 48 bytes that nobody can guess.
///
/// Returns the reason if there is no such tree.
pub fn key(secret: &[u8; 48], tree: u32) -> Result<String, String> {
    let (seed, name) = secret.split_at(32);
    let text = format!(
        "seed = \"{}\"\nname = \"{}\"\ntree = {tree}\nnext = 0\n",
        digits(seed),
        digits(name)
    );
    Key::read(&text).map(|key| key.to_string())
}

/// Signs `message` with the key in the file `key`. The leaf that signs is
/// counted off in the file first, and the file is on the disk before the
/// signature is returned: a signature that is lost costs a leaf, and no
/// leaf signs twice. The file stays readable for whom it was. While one signature is made, no other is: a second
/// file next to the key says so. If a signing is interrupted that file
/// stays, and can be removed: the key file is then as it was or counted.
///
/// Returns the reason if nothing was signed.
// IMPLEMENTS: REQ-BOOT-004
pub fn sign(key: &Path, message: &[u8]) -> Result<Vec<u8>, String> {
    let told = |error: std::io::Error| format!("{}: {error}", key.display());
    let read = || {
        let text = fs::read_to_string(key).map_err(told)?;
        Key::read(&text).map_err(|error| format!("{}: {error}", key.display()))
    };
    if read()?.reused {
        return read()?.sign(message);
    }
    let lock = key.with_extension("signing");
    let made = OpenOptions::new().write(true).create_new(true).open(&lock);
    made.map_err(|error| format!("{}: {error}", lock.display()))?;
    // Read once more: another signing may have counted before this one
    // was alone.
    let signed = read().and_then(|mut private| {
        let signature = private.sign(message)?;
        let counted = key.with_extension("counted");
        let mut file = File::create(&counted).map_err(told)?;
        // Whoever may not read the key may not read what replaces it.
        let allowed = fs::metadata(key).map_err(told)?.permissions();
        file.set_permissions(allowed).map_err(told)?;
        file.write_all(private.to_string().as_bytes())
            .map_err(told)?;
        file.sync_all().map_err(told)?;
        fs::rename(&counted, key).map_err(told)?;
        Ok(signature)
    });
    fs::remove_file(&lock).map_err(told)?;
    signed
}

#[cfg(test)]
mod tests {
    use super::*;
    use dertos_core::lms::verify;

    const SECRET: [u8; 48] = [0x3C; 48];

    /// A new key in a file of its own, in a directory for `test`.
    fn key_file(test: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("dertos-key-{}-{test}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let file = dir.join("key.toml");
        fs::write(&file, key(&SECRET, 5).unwrap()).unwrap();
        file
    }

    // TESTS: REQ-BOOT-004
    #[test]
    fn every_signature_is_valid_and_uses_a_leaf_of_its_own() {
        let file = key_file("counts");
        let (public, length) = public(&fs::read_to_string(&file).unwrap()).unwrap();
        for leaf in 0..3_u32 {
            let signature = sign(&file, b"a system").unwrap();
            assert_eq!(signature.len(), length);
            assert_eq!(signature[..4], leaf.to_be_bytes());
            assert!(verify(&public, b"a system", &signature));
            let text = fs::read_to_string(&file).unwrap();
            assert!(text.contains(&format!("next = {}\n", leaf + 1)), "{text}");
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_key_that_only_its_owner_reads_stays_so_when_it_is_counted() {
        use std::os::unix::fs::PermissionsExt;
        let file = key_file("private");
        fs::set_permissions(&file, fs::Permissions::from_mode(0o600)).unwrap();
        sign(&file, b"a system").unwrap();
        let mode = fs::metadata(&file).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o600);
    }

    // TESTS: REQ-BOOT-004
    #[test]
    fn a_key_whose_leaves_are_used_up_signs_nothing_more() {
        let file = key_file("used-up");
        let text = fs::read_to_string(&file).unwrap();
        fs::write(&file, text.replace("next = 0", "next = 31")).unwrap();
        assert!(sign(&file, b"the last").is_ok());
        let refused = sign(&file, b"one more").unwrap_err();
        assert!(refused.contains("every leaf"), "{refused}");
        let refused = sign(&file, b"and again").unwrap_err();
        assert!(refused.contains("every leaf"), "{refused}");
    }

    // TESTS: REQ-BOOT-004
    #[test]
    fn while_one_signature_is_made_no_other_is() {
        let file = key_file("locked");
        fs::write(file.with_extension("signing"), "").unwrap();
        let refused = sign(&file, b"a system").unwrap_err();
        assert!(refused.contains("key.signing"), "{refused}");
        assert!(fs::read_to_string(&file).unwrap().contains("next = 0\n"));
        fs::remove_file(file.with_extension("signing")).unwrap();
        assert!(sign(&file, b"a system").is_ok());
    }

    // TESTS: REQ-BOOT-004
    #[test]
    fn a_key_that_is_reused_signs_the_same_every_time_and_is_not_counted() {
        let file = key_file("reused");
        let text = fs::read_to_string(&file).unwrap() + "reused = true\n";
        fs::write(&file, &text).unwrap();
        let first = sign(&file, b"a system").unwrap();
        assert_eq!(sign(&file, b"a system").unwrap(), first);
        assert_eq!(fs::read_to_string(&file).unwrap(), text);
        let (public, _) = public(&text).unwrap();
        assert!(verify(&public, b"a system", &first));
    }

    // TESTS: REQ-BOOT-004
    #[test]
    fn what_is_no_key_is_refused_with_the_reason() {
        let text = key(&SECRET, 5).unwrap();
        assert!(Key::read(&text).is_ok());
        for (written, reason) in [
            ("tree = 5", "tree = 4"),
            ("tree = 5", "tree = 10"),
            ("seed = \"3c", "seed = \""),
            ("name = \"3c", "name = \"3"),
            ("name = \"3c", "name = \"zz"),
            ("next = 0", "next = -1"),
            ("next = 0", "nxet = 0"),
        ] {
            assert!(
                Key::read(&text.replace(written, reason)).is_err(),
                "{reason}"
            );
        }
        assert!(key(&SECRET, 4).is_err());
        assert!(sign(Path::new("/nonexistent/key.toml"), b"").is_err());
    }

    // TESTS: REQ-BOOT-003
    #[test]
    fn a_list_names_every_image_with_its_place_its_length_and_its_hash() {
        let listed = list(3, &[(0x4000, b"kernel"), (0x8000, b"task")]).unwrap();
        assert_eq!(listed.len(), dertos_boot::LIST);
        assert_eq!(listed[..8], [2, 0, 0, 0, 3, 0, 0, 0]);
        assert_eq!(listed[8..16], [0, 0x40, 0, 0, 6, 0, 0, 0]);
        assert_eq!(listed[16..48], dertos_core::sha256::sha256(b"kernel"));
        assert_eq!(listed[48..56], [0, 0x80, 0, 0, 4, 0, 0, 0]);
        assert!(listed[88..].iter().all(|byte| *byte == 0));
        let many = [(0, &b"image"[..]); 17];
        assert!(list(1, &many).is_err());
        assert!(list(1, &many[..16]).is_ok());
    }
}
