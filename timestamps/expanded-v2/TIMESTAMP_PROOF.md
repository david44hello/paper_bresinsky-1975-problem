# Cryptographic Timestamp Proof — paper_bresinsky-1975-problem (expanded-v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bresinsky-1975-problem (expanded-v2)`
- **Proof Package Generated:** `2026-12-23 18:51:51 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b122a4927e1ac69676e4ee3c99830ce817228bc3f370833a88665e080b06e36c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 18:51:49 UTC** (signed by DigiCert, serial `0xCD44E62A39E293C9AECE4F138BE3D870`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 18:51 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2_frozen.pdf` | 738,380 | `011faf01beb1a63ecc0d68e3ac23b9d39c78a141f60892cd0e74d0d4ae759fce` |
| `Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2.tex` | 155,223 | `b2571aa8f61701aeec120d2dbdd38f74d340cc68ddc4dd46d2853387d39b0f67` |
| `Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2_source.zip` | 55,750 | `097369b24be74247b9a0c580c7cbafb02ec7fce094fa64bec9a5ee82e51d352f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b122a4927e1ac69676e4ee3c99830ce817228bc3f370833a88665e080b06e36c`) at **`2026-12-23 18:51:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2_frozen.pdf.tsr` certifies `Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2_frozen.pdf` (SHA-256 `011faf01beb1a63ecc0d68e3ac23b9d39c78a141f60892cd0e74d0d4ae759fce`) at **`2026-12-23 18:51:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b122a4927e1ac69676e4ee3c99830ce817228bc3f370833a88665e080b06e36c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 18:51 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2_frozen.pdf.ots` certifies `Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2_frozen.pdf` (SHA-256 `011faf01beb1a63ecc0d68e3ac23b9d39c78a141f60892cd0e74d0d4ae759fce`) — **Pending Bitcoin confirmation — submitted 2026-12-23 18:51 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25577635
- **GitHub:** https://github.com/david44hello/paper_bresinsky-1975-problem/tree/expanded-v2
- **Wayback Machine** (`https://zenodo.org/records/25577635`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_bresinsky-1975-problem/tree/expanded-v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_bresinsky-1975-problem`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bresinsky-1975-problem (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2_frozen.pdf` and `Goel_Bresinsky_problem_1975_has_a_negative_answer_and_other_miscellanea_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
