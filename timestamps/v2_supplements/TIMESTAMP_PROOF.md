# Cryptographic Timestamp Proof — paper_fold-space-designability (v2_supplements)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_fold-space-designability (v2_supplements)`
- **Proof Package Generated:** `2026-12-20 17:41:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d7d6017d4a0588514bb482df818af34a6c3aca62902460ea4d1112d1f621b334`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 17:41:20 UTC** (signed by DigiCert, serial `0x0ACC0728153ACD63CF9C9507F4041440`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 17:41 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `companion_archive.tar.gz` | 12,742,216 | `36f03ecad849f6a026d0102a15b34280abc76a69324a1010aaa03b8792d21d5c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d7d6017d4a0588514bb482df818af34a6c3aca62902460ea4d1112d1f621b334`) at **`2026-12-20 17:41:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d7d6017d4a0588514bb482df818af34a6c3aca62902460ea4d1112d1f621b334`) — **Pending Bitcoin confirmation — submitted 2026-12-20 17:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25457070
- **GitHub:** https://github.com/david44hello/paper_fold-space-designability/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25457070`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Wayback Machine** (`https://github.com/david44hello/paper_fold-space-designability/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Software Heritage** (`https://github.com/david44hello/paper_fold-space-designability`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
