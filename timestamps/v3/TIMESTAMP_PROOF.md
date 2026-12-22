# Cryptographic Timestamp Proof — paper_fold-space-designability (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_fold-space-designability (v3)`
- **Proof Package Generated:** `2026-12-22 15:05:15 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cf96e26f006c641b3f9f9f4d434a67c9a0f995838a79dcee0698eb7ca74fe846`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 15:05:08 UTC** (signed by DigiCert, serial `0x3D272E5C29F07E59F17D0D870D8FA4E4`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 15:05 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `fold_space_designability_v3.pdf` | 1,065,769 | `dd144ea028653329d0aa3c387f64dc27a4e57bba46a77ee2167150bc0aeb53c5` |
| `fold_space_designability_v3.tex` | 116,449 | `78bd8fd8db6ddb7c2af43fea1671bccf8aac1a04563e8fa28db76eb720cb5358` |
| `fold_space_designability_v3_source.zip` | 372,648 | `9fb6704be6d59f6c1257ff5c8676413611a589448cdc4c880aa3539da3d35eee` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cf96e26f006c641b3f9f9f4d434a67c9a0f995838a79dcee0698eb7ca74fe846`) at **`2026-12-22 15:05:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `fold_space_designability_v3.pdf.tsr` certifies `fold_space_designability_v3.pdf` (SHA-256 `dd144ea028653329d0aa3c387f64dc27a4e57bba46a77ee2167150bc0aeb53c5`) at **`2026-12-22 15:05:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cf96e26f006c641b3f9f9f4d434a67c9a0f995838a79dcee0698eb7ca74fe846`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `fold_space_designability_v3.pdf.ots` certifies `fold_space_designability_v3.pdf` (SHA-256 `dd144ea028653329d0aa3c387f64dc27a4e57bba46a77ee2167150bc0aeb53c5`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25531583
- **GitHub:** https://github.com/david44hello/paper_fold-space-designability/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25531583`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_fold-space-designability/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_fold-space-designability`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_fold-space-designability (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `fold_space_designability_v3.pdf` and `fold_space_designability_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
