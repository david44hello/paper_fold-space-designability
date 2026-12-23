# Cryptographic Timestamp Proof — paper_fold-space-designability (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_fold-space-designability (v4)`
- **Proof Package Generated:** `2026-12-23 02:45:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5a4f1493285a07a935eb6e280dc03f5d371209550a22d2208807540fbc492099`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:45:13 UTC** (signed by DigiCert, serial `0xA6F3CB42E7B9344D13561FB3E353F6B9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `fold_space_designability_v4.pdf` | 1,065,982 | `7856e7c0bacc2ac2feeb7e061888faa74355c1ba415572525391dfa2cc3457ff` |
| `fold_space_designability_v4.tex` | 116,675 | `27cab3fd97006ef7553e1df7bd3d11ab33a3409d117738fa8cb3917e0a47370e` |
| `fold_space_designability_v4_source.zip` | 372,680 | `85651fcff4ab63d9093ea8847f7cd3d34a95190a881c7872c3d696b095e4f1e6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5a4f1493285a07a935eb6e280dc03f5d371209550a22d2208807540fbc492099`) at **`2026-12-23 02:45:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `fold_space_designability_v4.pdf.tsr` certifies `fold_space_designability_v4.pdf` (SHA-256 `7856e7c0bacc2ac2feeb7e061888faa74355c1ba415572525391dfa2cc3457ff`) at **`2026-12-23 02:45:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5a4f1493285a07a935eb6e280dc03f5d371209550a22d2208807540fbc492099`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `fold_space_designability_v4.pdf.ots` certifies `fold_space_designability_v4.pdf` (SHA-256 `7856e7c0bacc2ac2feeb7e061888faa74355c1ba415572525391dfa2cc3457ff`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549534
- **GitHub:** https://github.com/david44hello/paper_fold-space-designability/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549534`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_fold-space-designability/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_fold-space-designability`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `fold_space_designability_v4.pdf` and `fold_space_designability_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
