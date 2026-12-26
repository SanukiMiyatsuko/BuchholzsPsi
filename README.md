# BuchholzsPsi

Buchholz の ψ と、その仲間の順序数表記を三つ、Lean 4 で形式化したもの。
基本列の整礎性と共終性、標準形の特徴づけを証明している。

## 三つの体系

体系ごとにフォルダと名前空間を分けてあり、三つを同時に import できる。

| フォルダ・名前空間 | 体系 | 添字 |
|---|---|---|
| `Buchholz` | Buchholz の ψ | 自然数（ω はない） |
| `ExtendedBuchholz` | 拡張 Buchholz の ψ | 項 |
| `SideMushroom` | 独自の体系。項と順序の形は `Buchholz` と同じで、`P (l+1) Z Z` の共終数が `Mah l` になり、`P l b Z` の形の共終数もある | 自然数 |

どの体系でも、同じ役割のものには同じ名前を付けてある。

- `T`: 項。`Z` が 0、`P a b c` が ψ_a(b) + c にあたる。
- `fund a t`: 基本列 a[t]。`t` も項で、a の共終数が ω のときは、`t` に並ぶ `P` の数が番号になる。
- `fundStep b a`: `b` が `a` の基本列の項であること。`SideMushroom` では `SubOT` の上の関係。
- `isNF`: 標準形。
- `isOT`: 決まった出発点から `fund` をくり返して得られる項。
- `isSubOT`: `isOT` を満たす項の部分項。`SideMushroom` では、これを満たす項の型を `SubOT` と書く。

## 主な定理

| 内容 | `Buchholz` | `ExtendedBuchholz` | `SideMushroom` |
|---|---|---|---|
| `fundStep` の整礎性 | `fundStep_wellFounded`（すべての項）<br>WellFounded.lean | `fundStep_wellFounded`（標準形）<br>WellFounded.lean | `SubOT.fundStep_wellFounded`（`isSubOT`）<br>isOT.lean |
| 標準形の上での `<` の整礎性 | `wf_NF`<br>isNF.lean | `wf_NF`<br>WellFounded.lean | `T.nf_wf`<br>WellFounded.lean |
| 標準形が基本列で閉じること | `isNF_fund`<br>isNF.lean | `isNF_fund`<br>isNF.lean | `T.fund_spec`（`P 0 (P 1 Z Z) Z` 未満）<br>isNF.lean |
| 基本列の共終性 | `exists_fundStep`、`fund_cofinal`<br>isNF.lean | `exists_fundStep`、`fund_cofinal`<br>isNF.lean | `exists_fundStep`（標準形）<br>isNF.lean<br>`fund_cofinal`（`isOT`）<br>isOT.lean |
| 共終数が `Om`（`SideMushroom` では `Mah` か `Om`）のとき、`fund a` が正規関数であること | `fund_mono`、`fund_cont`<br>isNF.lean | `fund_mono`、`fund_cont`<br>isNF.lean | `fund_mono`、`fund_cont`<br>isNF.lean |
| バッハマン性 | `bachmann`<br>isNF.lean | `bachmann`<br>isNF.lean | `bachmann`<br>isNF.lean |
| `<` と `fundStep` の推移閉包の同値 | `lt_iff_transGen`<br>isNF.lean | `lt_iff_transGen`<br>isNF.lean | `SubOT.lt_iff_transGen`（`isSubOT`）<br>isOT.lean |
| `isOT` は、ある項より小さい標準形と同じ | `isOT_iff`<br>isOT.lean | `isOT_iff`<br>isOT.lean | `isOT_iff`<br>isOT.lean |
| `isSubOT` は標準形と同じ | `isSubOT_iff_isNF`<br>isOT.lean | `isSubOT_iff_isNF`<br>isOT.lean | `isNF_iff_isSubOT`<br>isOT.lean |
| 標準形の有限の判定 | なし | なし | `isNF.check_iff_isSubOT`<br>isOT.lean |

証明を短くするために定義を書き換えたところがある。元の定義は各体系の `Orig` に残してあり、
今の定義と同値なことを `Buchholz/isNFiff.lean`、`ExtendedBuchholz/level1iff.lean`、`SideMushroom/level2iff.lean` で証明している。
`SideMushroom` の基本列だけは、標準形の上で一致する。

## ビルド

```
lake build
```

Lean v4.36.0 で動く。Mathlib などのライブラリは使っていない。
主な定理が依存する公理は `propext` と `Quot.sound` だけで、`Classical.choice` は使っていない。
各ファイルの終わりの `#print axioms` で確かめられる。

## 参考文献

### 論文

- W. Buchholz, *A new system of proof-theoretic ordinal functions*, Annals of Pure and Applied Logic 32 (1986), 195–207.
  — `Buchholz` の項・順序・標準形と、標準形が基本列で閉じることの証明。`ExtendedBuchholz` の同じ証明は、これを添字も項の場合に広げたもの。
- W. Buchholz, *An independence result for (Π¹₁-CA)+BI*, Annals of Pure and Applied Logic 33 (1987), 131–155.
  — `Buchholz` の基本列と整礎性の証明。
- T. Arai, *Wellfoundedness proof with the maximal distinguished set*, [arXiv:2211.08619](https://arxiv.org/abs/2211.08619) (2022).
  — `ExtendedBuchholz` の整礎性の証明の方法。

### 記事

- P進大好きbot, [Ordinal Notation Associated to Extended Buchholz's OCF](https://googology.fandom.com/wiki/User_blog:P%E9%80%B2%E5%A4%A7%E5%A5%BD%E3%81%8Dbot/Ordinal_Notation_Associated_to_Extended_Buchholz%27s_OCF), Googology Wiki (2019).
  — `ExtendedBuchholz` の項・順序・基本列・標準形。
- みずどら, [EBOCFの順序数表記と標準形判定](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:%E3%81%BF%E3%81%9A%E3%81%A9%E3%82%89/EBOCF%E3%81%AE%E9%A0%86%E5%BA%8F%E6%95%B0%E8%A1%A8%E8%A8%98%E3%81%A8%E6%A8%99%E6%BA%96%E5%BD%A2%E5%88%A4%E5%AE%9A), 巨大数研究 Wiki (2024).
  — `ExtendedBuchholz` の項の形と標準形の条件。

拡張 Buchholz の ψ は Denis Maksudov による。

### 文献との違い

- `Buchholz` の添字は自然数だけで、ω はない。
- 論文の基本列には共終にならない場合があるので、`Buchholz` の `fund` はそこを反復に替えた。
- `ExtendedBuchholz` の `fund` は、後続の引数の場合に、記事より番号が一つ進んでいる。
- `SideMushroom` の体系は独自のもの。整礎性の証明は最大特異集合の方法にあたる。

## ライセンス

[MIT](LICENSE)
