# Cryptographic Timestamp Proof — paper_bresinsky-1975-problem (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bresinsky-1975-problem (v3)`
- **Proof Package Generated:** `2026-12-23 03:38:40 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `328b854abd923d470d25354b10d85ac352cd8eb9bbcb81573dd151c8b0dda0b3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:38:33 UTC** (signed by DigiCert, serial `0xE44D29A3CD9C0D282799B52DDEEAEC1B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:38 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Bresinsky_problem_1975_has_a_negative_answer_v3_frozen.pdf` | 636,552 | `e5eb1042ee435a6184d878f2cfc5ad8cedf4d7318d449e89f4def0698ebae9c3` |
| `Goel_Bresinsky_problem_1975_has_a_negative_answer_v3.tex` | 88,479 | `b4f9811c40e85fcb1026d0c75bb1a564233a6438bf80c18e82c82c8113b8a5be` |
| `Goel_Bresinsky_problem_1975_has_a_negative_answer_v3_source.zip` | 37,170 | `1eded96ab10105a71f8eded5df6ac098ab5815121e81756632a152b2ed7bbbcb` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `328b854abd923d470d25354b10d85ac352cd8eb9bbcb81573dd151c8b0dda0b3`) at **`2026-12-23 03:38:33 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Bresinsky_problem_1975_has_a_negative_answer_v3_frozen.pdf.tsr` certifies `Goel_Bresinsky_problem_1975_has_a_negative_answer_v3_frozen.pdf` (SHA-256 `e5eb1042ee435a6184d878f2cfc5ad8cedf4d7318d449e89f4def0698ebae9c3`) at **`2026-12-23 03:38:33 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `328b854abd923d470d25354b10d85ac352cd8eb9bbcb81573dd151c8b0dda0b3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Bresinsky_problem_1975_has_a_negative_answer_v3_frozen.pdf.ots` certifies `Goel_Bresinsky_problem_1975_has_a_negative_answer_v3_frozen.pdf` (SHA-256 `e5eb1042ee435a6184d878f2cfc5ad8cedf4d7318d449e89f4def0698ebae9c3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550725
- **GitHub:** https://github.com/david44hello/paper_bresinsky-1975-problem/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550725`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bresinsky-1975-problem/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bresinsky-1975-problem`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bresinsky-1975-problem (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Bresinsky_problem_1975_has_a_negative_answer_v3_frozen.pdf` and `Goel_Bresinsky_problem_1975_has_a_negative_answer_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
