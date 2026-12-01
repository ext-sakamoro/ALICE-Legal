# Changelog

All notable changes to ALICE-Legal will be documented in this file.

## [Unreleased]

### Security
- 依存: alice-sign を 0.3 (main 8103766) に上げた 公開鍵は alice-sign の側で読む時に点を検査する (曲線上にない・正規形でない・小さい位数の鍵を拒否) ので、`SignedContract::verify_threshold` が同じ鍵の別の byte 表現を別の署名者として数えることはない 鍵・署名の byte 列は同じ
- 依存: alice-sign を 0.2 に上げた (ed25519-dalek 3 / curve25519-dalek 5.1.0) RUSTSEC-2026-0620 (curve25519-dalek 4.x の AVX-512 backend の scalar 乗算) の版を lock から外す 鍵・署名の byte 列は同じ (alice-sign の golden で固定)

### 破壊的変更
- 監査の log を entry ごとに連鎖させた: `AuditEntry::prev_hash` (log id と前の entry の記録全体の v2 識別子、最初の entry は log id と sequence 0 の識別子)、`AuditLog::head` と `AuditLog::verify_chain(&head)` を追加 `AuditLog::new()` は `AuditLog::new(log_id)` に変わり、`Default` を外した 検出するもの・しないもの (log の外に持った head に対してだけ切り詰めと延長を検出する) は `audit` の module doc に記載
- `AuditEventKind` に `DocumentAnalyzed` / `TemplateCompiled` を追加 (網羅の match は新しい kind を扱う必要がある)
- FFI: `alice_audit_new(log_id)` に変更し、`alice_audit_head` / `alice_audit_verify_chain` を追加、kind の 8 / 9 に新しい kind UE5 / Unity binding も同じ
- 記録の識別子を FNV-1a 64 bit から LawIdHasher v2 (ALICE-Zip `law_id`、32 byte) に変更 audit / procedure の actor・content・prev、dispute の reason、oracle の id・name・data、penalty の record、contract の content・condition の description と evaluator、statute の title と clause の content が `[u8; 32]` (`law_id::Digest`) になる `OracleRegistry::register` は `Digest` を返し、`find_oracle` / `deactivate` と `OracleResponse::oracle_id` も `Digest` を取る
- `hash_utils` (`fnv1a`) を削除し、`law_id` (`Digest` / `ZERO` / `LEGAL_SEMANTICS_ID` / `hasher` / `text` / `data`) を追加
- 手続きの連鎖の link は手続きの id と前の段の記録全体 (sequence・kind・actor・timestamp・content・link) の v2 識別子、最初の段の link は手続きの id と sequence 0 の v2 識別子
- `Procedure::verify_chain(&self)` を `verify_chain(&self, expected_head: &Digest)` に変更し、`Procedure::head` (次の段が持つ link) を追加 段の外に持った head と照合し、段の位置 (sequence が index と一致) も確かめる 検出するもの・しないものは `procedure` の module doc に記載
- FFI: `alice_procedure_verify_chain(proc, head)` (32 byte の head を取る) に変更し、`alice_procedure_head(proc, out)` を追加 UE5 / Unity binding も同じ

### Changed
- CI: 公開文の検査 (`scripts/public_text.sh` / `.github/workflows/public-text.yml` / `scripts/test_public_text.py`) を ALICE-Audit の版にそろえ、検査器の pin を ALICE-Law a5824065 に上げた 枝の最初の push はその push が新しく公開する commit だけを読む `.github/shared-files-pin` を足し、共有 file の版上げが pin の更新で届くようにした
- 依存: alice-zip を 0.12 に (展開は上限付きだけの版、この crate は展開を呼ばない) lock は alice-zip 6c5fc8b / alice-det-math 6269efc、記録の識別子は不変 (`LawIdHasher` の golden で確かめた)

### Added
- `AuditLog::append_with`: 割り当てた sequence を content を作る closure に渡して entry を足す (closure が panic すると log は変わらない)
- `AuditEventKind::tag` (`const fn`): 種類ごとの連鎖の link が持つ名前 (`document-analyzed` 等)
- 試験 `tests/audit_chain.rs` (各 entry の書き換え・削除・入れ替え・切り詰め・延長・別の log からの継ぎ合わせを段の外の head で検出し、自分の head に対しては切り詰めを検出できないこと) と `tests/law_id_golden.rs` の監査の連鎖の識別子
- 試験 `tests/identifier_collision.rs` (FNV-1a 64 bit で衝突する 2 つの文字列で、各記録の識別子が別になることと oracle の応答の照合を確かめる) 、`tests/law_id_golden.rs` (ALICE-Zip の独立実装で計算した識別子) と `tests/procedure_chain_record.rs` (各段の各 field の書き換え、段の削除・入れ替え・切り詰め・延長、別の手続きへの移動で連鎖の照合が失敗する)
- 依存 `alice-zip` (git)、`deny.toml` の allow-git に ALICE-DetMath と ALICE-Zip

### Security
- CI: `security-audit.yml` を追加 毎回新しい解決で `cargo audit` と `cargo deny --all-features check all` を走らせ、解決と deny の graph がこの crate を含むこと (0 件は失敗) を検査する ignore する勧告は無い 週次は火曜 02:47 UTC
- `deny.toml` を追加: alice-sign の git source を許可

### Added
- CI: `Test (public siblings)` job `cargo test --all-features` を走らせ、cargo の失敗、失敗した試験、通った試験が 166 件未満のどれでも失敗 `ci/**` の branch でも走る `scripts/preflight.sh` は生成し直して同じ step を持つ

### Changed

- 依存: alice-zip (rev 2261941、det-math 0.5.2 を引いていた) と alice-sign (rev 8a1b00d) を ALICE の各 repo の main (git、branch、版を指定: zip 0.11.0 / sign 0.1.0) に変え、alice-det-math は zip を通して 0.6.1 になった 識別子は変わらない (LawIdHasher v2 の 14 個の記録値の試験 `tests/law_id_golden.rs` がそのまま通る、ALICE-Legal の識別子は文字と整数だけで算術を使わない) `Cargo.lock` を追跡し、試験は `--locked`、CI に lock の alice-* がすべて git から来て alice-det-math が 1 つ以下であることを確かめる step を足した security-audit は commit した lock を検査する 共有の `sibling_coverage_guard` (試験も) を ALICE-Law の計画の版にした (git で引く依存も sibling として数える、この crate では 2 件) `scripts/preflight.sh` は生成し直した
- `alice-sign` の git rev を 8a1b00d に上げた (HMAC-SHA256 の追加のみ、使っている API と byte 列は同じ)
- `src/ffi.rs` と UE5 / Unity binding の license の行を `SPDX-License-Identifier: LicenseRef-Proprietary` に変更
- `signed_contract` の Ed25519 / SHA-256 / `MerkleTree` と時刻印 (`TimeStamp` / `TimeStampToken`) を `alice-sign` (MIT OR Apache-2.0、公開、git rev 6b79a0ba、feature `timestamp`) から取るようにした 型と byte 列は同じ (これまでの依存先も同じ実装) 公開の source だけで build できる
- CI: 公開する文面の検査 (`Public text` workflow、`scripts/public_text.sh`) を追加 ALICE-Law の `scripts/public_text_check.py` を `.github/public-text-pin` の revision で取得し、SHA-256 が一致した時だけ使って、HEAD の全 tracked file (path と本文) と送った commit (message・追加行・追加 path) を読む 何も比較できなければ失敗する preflight でも走る

## [0.1.0] - 2026-02-23

### Added
- `statute` — `StatuteTree`, `Clause`, `ClauseKind` (Obligation/Prohibition/Right/Penalty/Definition/Procedural), hierarchical clause indexing
- `contract` — `Contract`, `Obligation`, `ContractStatus`, deterministic obligation fulfilment tracking
- `procedure` — `Procedure`, `ProcedureStep`, `StepKind`, tamper-evident hash-chained event stream
- `audit` — `AuditLog`, `AuditEntry`, `AuditEventKind`, entity and time-range indexed immutable log
- `hash_utils` — FNV-1a shared hashing utility
- Zero external dependencies
- 91 unit tests + 1 doc-test

### Fixed
- `or_insert_with(Vec::new)` → `or_default()` in audit.rs and statute.rs (clippy)
