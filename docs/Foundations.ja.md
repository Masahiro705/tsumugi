# 正則性を入れると、どの排中律が戻るか

`#print axioms ZF.logic` の公理一覧は空になる。それでも、引数 `z : ZF E M` があれば、領域 $M$ の任意の一階式について排中律を証明できる。**証明項が使う公理定数**と、**引数として受け取る数学的仮定の強さ**を別々に調べる理由がここにある。

標準的な ZF・ZFC は古典一階論理で定式化する。紬では Lean の構成的な証明で、古典的なモデルに関する条件付き定理も扱う。モデルの存在は仮定する。

## 1. 何を帰納法の根拠にするか

| Lean の型 | 何が手に入るか |
| --- | --- |
| `_root_.WellFounded E` | 外部の各点に対する `Acc E`。全体の上で再帰や帰納法を行える |
| `SetInduction E M` | 内部パラメータを持つ式について、全ての要素で成立すればその集合でも成立する性質を全域に広げられる |
| `Foundation E M` | 実際に元を持つ各内部集合に、他の元を要素に持たない極小元が存在する |

`setInduction_of_wellFounded` は任意の領域 $M$ で使える。推移性も選択も不要である。正則性で使う「元を持つ」は存在量化で書いた。空集合と等しくないという否定形とは区別する。

[三点のテスト](../TsumugiTest/Foundations.lean)では、任意の命題 $P$ について $o∈s$ と $s∈a$ を常に認め、$o∈a$ は $P$ のときに限り認める。他の辺はない。$o,s,a$ の順にアクセシビリティを証明できる。一方、$a$ の極小元が $o$ なら $P$、$s$ なら $¬P$ である。逆も成立する。この例で正則性はちょうど $P∨¬P$ と同値になる。三点が集合論の全公理を満たすとは仮定していない。

## 2. 正則性と分出の組み合わせ

空集合 $o$ と対形成を使い、$s=\{o\}$ と $a=\{o,s\}$ を作る。判定したい式 $φ$ を使って

$$
b=\{x∈a\mid x=s\lor φ\}
$$

を分出する。$s∈b$ は無条件に成り立つ。正則性を $b$ に適用し、極小元 $m$ を一つ取る。$m∈b$ から得られる選言を使う。

- $φ$ の側なら終了する。
- $m=s$ の側なら、$φ$ を仮定すると $o∈b$ かつ $o∈m$ となって極小性に反する。従って $¬φ$。

この証明には、元の等号に対する一般の判定手続きも、選択関数も要らない。$φ$ が有界なら、分出に使った式も有界である。

逆向きでは、$a$ に極小元があるという**有界式**だけを場合分けする。極小元がないと仮定すると「$x∉a$」が帰納的になる。実際、$x$ の全要素が $a$ に入らないときに $x∈a$ なら、まさに $x$ が極小元である。集合帰納法を適用すると $a$ の元がなくなり、最初の存在仮定に反する。

| 前提 | [証明した同値](../Tsumugi/SetTheory/Foundation.lean) |
| --- | --- |
| 空集合・対・全分出・集合帰納法 | `Foundation E M ↔ FormulaEM E M` |
| 空集合・対・有界分出・集合帰納法 | `Foundation E M ↔ BoundedFormulaEM E M` |

正則性から排中律へ進む向きには集合帰納法が要らない。逆向きには分出・空集合・対が要らない。IZF では、有界式の排中律を足すだけで全内部式の排中律まで回復する。

さらに、この最後の推論には集合帰納法も正則性も要らない。
内部で $x∈a$ となる一組を固定し、全分出で $b=\{y∈a\mid φ\}$ を作る。
ここで $φ$ は $y$ に依存せず、既に与えられた内部パラメータだけを使う。
すると $x∈b\iff φ$ となる。左辺は原子式なので有界式の排中律を使える。
この証明が `formulaEM_of_mem` である。空集合と対からは $∅∈\{∅\}$ を使えばよい。
有界分出だけでは、非有界な $φ$ に対してこの $b$ を作る手順が使えない。
任意の Lean 命題 $P$ を同じ方法で扱うには、たとえば外部分出が要る（`truthRepresentation_of_mem`）。

```lean
import Tsumugi.SetTheory.ZF

open Tsumugi.SetTheory

variable {U : Type} {E : MembershipRel U} {M : Class U}

example (wf : _root_.WellFounded E) : SetInduction E M :=
  setInduction_of_wellFounded wf

example (h : CZF E M) : Foundation E M ↔ BoundedFormulaEM E M :=
  h.foundation_iff_boundedFormulaEM

example (h : IZF E M) (b : BoundedFormulaEM E M) : ZF E M :=
  h.toZF (h.formulaEM_of_bounded b)

example (z : ZF E M) : FormulaEM E M := z.logic
```

## 3. 構成的な入口を選ぶ

[個別の原理](../Tsumugi/SetTheory/Principles.lean)と[理論の組み立て](../Tsumugi/SetTheory/Constructive.lean)を分けた。いずれの図式も対象言語の式と領域内のパラメータで量化する。領域の外の対象を証人として使わない。

| 型 | 採用した条件 |
| --- | --- |
| `ConstructiveBase` | 外延性・対・和集合・強い無限公理・集合帰納法。空集合は最小の帰納的集合から取り出す |
| `IZF` | 共通部分に全分出・冪集合・集出（Collection）を加える |
| `CZF` | 共通部分に有界分出・強集出（Strong Collection）・部分集合集出（Subset Collection）を加える |

通常の集出で得た集合には使わない出力が混じってもよい。全分出があれば入力と対応する出力だけを残せる。これが `Collection.strong` である。強集出した関係が一価なら、その集合がちょうど像になる。このため両理論で置換を導ける。IZF では出力の上界の内部冪集合を使い、追加パラメータによらず一つの族を取れるので `IZF.toCZF` も得られる。

**既存の ZF コードの移行**　`z.logic` は定理として引き続き使用できる。構造体リテラルの `logic := ...` は削除する。位置指定の `ZF.mk` やパターンマッチでは旧先頭引数を除く。内側の分出を置換から作る `Constructible.innerModel_of_logic` では、その構成に必要な論理を引き続き引数で渡す。

## 4. 内部の論理が Lean の命題に届く経路

`FormulaEM E M` が判定できるのは、指定した構造で解釈した一階式である。任意の Lean の命題 $P$ を式に埋め込む機能は付かない。次のような橋を別途渡すと状況が変わる。

- `ExternalSeparation` は任意の Lean 述語での分出を許す。前節の $φ$ に任意の $P$ を入れられるので、空集合・対・正則性があれば `EM` が従う。
- `TruthRepresentation` は任意の $P$ と同値な内部の原子式 $x∈y$ が存在するという仮定である。有界式の排中律だけでも `EM` が従う。外部分出で単集合を $P$ によって切ればこの表現が得られる。
- `BaireCode` は外部の全てのプレイを符号化する。[符号についての定理](../Tsumugi/SetTheory/Omniscience.lean)では、推移的で全符号を含む領域に有界式の排中律があれば `LPO` が従う。二進列をプレイに直し、零列との符号の差を両方向に有界式で調べる。差のある桁が見つかれば有限の先頭部分に真の項がある。差がなければ各座標はゼロである。`Worlds.lpo` は外側の ZF と符号だけを使う。内側の $L(ℝ)$ における有界式の排中律からも、外側の ZF を仮定せずに同じ結論が出る（`LReal.lpo`）。

`WEM` は全命題について $¬P∨¬¬P$ を、`LPO` は全二進列について真の項が存在するか全項が偽であるかを述べる。どちらも `EM` の帰結だが、ここで逆向きは仮定しない。

## 5. 条件付き定理を監査する

```lean
import Tsumugi.Audit

open Tsumugi Tsumugi.SetTheory

#tsumugi_check ZF.logic []
#tsumugi_consequences ZF.logic [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences CZF.replacement []
#tsumugi_consequences Worlds.powerGap [LPO, FormulaEM, BoundedFormulaEM]

theorem internalTest {U : Type} {E : MembershipRel U} {M : Class U}
    (_a : Pairing E M ∧ EmptySetExists E M)
    (_b : BoundedFormulaEM E M ∧ Separation E M) : True := trivial

#tsumugi_check internalTest []
#tsumugi_consequences internalTest [FormulaEM, BoundedFormulaEM]

theorem exampleBridge {U : Type} {E : MembershipRel U} {M : Class U}
    (_z : ZF E M) (_s : ExternalSeparation E M) : True := trivial

#tsumugi_check exampleBridge []
#tsumugi_consequences exampleBridge [EM, WEM, LPO, FormulaEM, BoundedFormulaEM]
#tsumugi_audit exampleBridge
```

最後の例の結論は単に `True` であり、証明は二つの仮定を使わない。それでも同じ $E,M$ についてこれらを渡せる人は `EM` を導ける。監査では型から取り出した入力を[登録した補題](../TsumugiTactic/Consequences.lean)に適用し、組み立てた項を局所文脈の中でカーネルに検査させる。異なる領域の仮定を結びつける誤りは[回帰テスト](../TsumugiTest/Foundations.lean)で調べている。

導いた事実を再び入力に加え、新しい型の事実がなくなるまで検査する。
たとえば `internalTest` では、連言の取り出し、所属の一例の構成、全分出による式の判定を順に行える。
規則を記載する順番には依存しない。新しい事実を含む組だけを試し、同じ型が再び現れたらそこで止める。
型の比較には関係と領域が含まれる。証明項の公理依存も共有部分の上限内か確認する。

他の分野でも、引数の具体的な型に注意が要る。

| 入力の例 | 導ける原理 |
| --- | --- |
| `UniqueChoice` や個別の `Decidable P` | 単独ではこの検査に一般の排中律の規則はない |
| `AC`、`Selector`、データを返す `Run` | `EM`。宇宙レベルの違いは二点の族を持ち上げて扱う |
| 任意の充足可能な自然数述語に対する最小元の存在 | `EM`。述語 $n=1∨P$ で試す |
| `StableZero RealCut`、`ZeroCases RealCut`、`DecidableEq RealCut` | `EM`。$-1$ と、$P$ の場合にだけ加える $0$ の上限を使う。一般の係数型や located cut にこの議論は適用しない |
| `Game.DetOn Game.Requests` | `WEM` と `LPO` |
| `Game.AD` または `Game.DetOn Game.FiniteHorizon` | 定数ゲームで `EM`。内部の AD とは量化範囲が異なる |
| 非自明な有限群で全ての正規部分群に重複のない完全な列挙が存在する | `EM`。単位元以外の元と群の有限性も照合する |

`#tsumugi_consequences` のリストは外部の `EM, WEM, LPO`、内部の `FormulaEM, BoundedFormulaEM` の順である。表示には `#tsumugi_audit` を使う。軽量な `Tsumugi.Tactic` では読み込んだ補題だけが対象になる。一括検査には `Tsumugi.Audit` を使う。

**検査の限界**　候補は外側の引数と登録した規則の順方向の合成に限定される。入れ子の連言を分解し、略記も一部展開する。選言の片方や含意の結論を無条件には採用しない。任意の定義や同値な言い換えを全て探索する機能はない。空の一覧は独立性や無矛盾性の証明にはならない。共有部分の CI はさらに宣言の型全体が無条件の `EM`・`WEM`・`LPO` と定義的に等しくないかを検査する。
