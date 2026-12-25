/-!
# level2 の表記系: SubOT の整礎性・基本列の共終性・標準形の判定

1. 定義と順序
2. 標準形 `isNF`: 条件を一つの再帰関数 `G` で書き、文脈 `Fw` に沿った扱い方をまとめる
3. 整礎性: 標準形の全体が整礎であること(`nf_wf`)
4. 基本列: 項が標準形になり、もとの項に追いつくこと(`good`)
5. 結論: `fund_cofinal`、`isNF_iff_isSubOT`、`SubOT.wellFounded`、`SubOT.fundStep_wellFounded`、有限の判定

元の定義との同値は level2_iff.lean にある。
-/

/-! ## 1. 定義と順序 -/

inductive T where
| Z
| P (n : Nat) (s1 s2 : T)
deriving DecidableEq

open T

def lt : T → T → Prop
| _, Z => False
| Z, _ => True
| P a b c, P a' b' c' => a < a' ∨ a = a' ∧ (lt b b' ∨ b = b' ∧ lt c c')

instance : LT T := ⟨lt⟩
instance : LE T := ⟨fun s t => s < t ∨ s = t⟩

instance decLt : ∀ s t : T, Decidable (s < t)
| Z, Z | P _ _ _, Z => .isFalse id
| Z, P _ _ _ => .isTrue trivial
| P a b c, P a' b' c' =>
  have := decLt b b'; have := decLt c c'
  inferInstanceAs (Decidable (a < a' ∨ a = a' ∧ (_ ∨ _ ∧ _)))

/-- `Mah l` の上端。 -/
abbrev M (l : Nat) : T := P (l + 1) Z Z

def iter (F : T → T) : T → T
| Z => F Z
| P _ _ s => F (iter F s)

/-- `dom` の値と、それを引数とする `fund`。`Om l L h A E` では `fund` は `A ∘ E`、`h` は `fund L`、
`E` の値は添字が `l` 以下で始まる部分。 -/
inductive D where
| zero
| one (x : T)
| om (f : T → T)
| Mah (l : Nat) (f : T → T)
| Om (l : Nat) (L : T) (h A E : T → T)

/-- 添字 `a` の節 `g` をかぶせる。 -/
def D.map (a : Nat) (g : T → T) : D → D
| zero => zero
| one x => one (g x)
| om f => om fun t => g (f t)
| Mah l f => Mah l fun t => g (f t)
| Om l L h A E => if a = l then Om l L h id fun t => g (A (E t)) else Om l L h (fun t => g (A t)) E

def df : T → D
| Z => .zero
| P a b Z =>
  match df b with
  | .zero => match a with
    | 0 => .one Z
    | l + 1 => .Mah l id
  | .one x => .om (iter (P a x))
  | .om f => .om fun t => P a (f t) Z
  | .Mah l f =>
    if a < l then .om fun t => P a (iter (fun x => f (P l x Z)) t) Z
    else if a = l then .Om l b f id id
    else .Mah l fun t => P a (f t) Z
  | .Om l L h A E =>
    if a < l then .om fun t => P a (iter (fun x => A (E (P l (h (P l x Z)) Z))) t) Z
    else if a = l ∧ b < L then .om fun t => P a (A (iter (fun x => E (P l (h x) Z)) t)) Z
    else (D.Om l L h A E).map a (P a · Z)
| P a b c => (df c).map a (P a b)

theorem nn {p : Prop} {a b : Nat} (h : a < b) (h' : b ≤ a) : p := absurd h (Nat.not_lt_of_le h')

namespace T

variable {a a' : Nat} {b c b' c' : T}

theorem not_lt_Z (t : T) : ¬ t < Z := by cases t <;> exact id

theorem Z_le : ∀ t : T, Z ≤ t
| Z => .inr rfl
| P _ _ _ => .inl trivial

theorem lt_P : P a b c < P a' b' c' ↔ a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c < c') := .rfl

theorem irrefl : ∀ t : T, ¬ t < t
| Z => id
| P a b c => by simp [lt_P, irrefl b, irrefl c]

theorem trans : ∀ {s t u : T}, s < t → t < u → s < u
| _, Z, _, h, _ | _, _, Z, _, h => (not_lt_Z _ h).elim
| Z, P _ _ _, P _ _ _, _, _ => trivial
| P _ _ _, P _ _ _, P _ _ _, h, h' => by
  rw [lt_P] at *
  obtain h | ⟨rfl, h | ⟨rfl, h⟩⟩ := h <;> obtain h' | ⟨rfl, h' | ⟨rfl, h'⟩⟩ := h' <;>
    first | exact .inl (by omega) | simp [*, trans h]

theorem total : ∀ s t : T, s < t ∨ t ≤ s
| Z, Z => .inr (.inr rfl)
| Z, P _ _ _ => .inl trivial
| P _ _ _, Z => .inr (.inl trivial)
| P a b c, P a' b' c' => by
  obtain h | rfl | h := Nat.lt_trichotomy a a' <;> simp [lt_P, LE.le, *]
  obtain h | h | rfl := total b b' <;> simp [*]
  obtain h | h | rfl := total c c' <;> simp [*]

theorem le_lt {s t u : T} (h : s ≤ t) (h' : t < u) : s < u := h.elim (trans · h') (· ▸ h')
theorem lt_le {s t u : T} (h : s < t) (h' : t ≤ u) : s < u := h'.elim (trans h) (· ▸ h)
theorem le_le {s t u : T} (h : s ≤ t) (h' : t ≤ u) : s ≤ u := h'.elim (.inl <| le_lt h ·) (· ▸ h)
theorem absurd_le {p : Prop} {s t : T} (h : s < t) (h' : t ≤ s) : p := (irrefl _ (lt_le h h')).elim
theorem lt_P1 (h : b < b') : P a b c < P a b' c' := .inr ⟨rfl, .inl h⟩
theorem lt_P2 (h : c < c') : P a b c < P a b c' := .inr ⟨rfl, .inr ⟨rfl, h⟩⟩
theorem le_P1 (h : b ≤ b') : P a b Z ≤ P a b' Z := h.imp lt_P1 (congrArg (P a · Z))
theorem le_P2 (h : c ≤ c') : P a b c ≤ P a b c' := h.imp lt_P2 (congrArg _)

theorem le_P : P a b c ≤ P a' b' c' ↔ a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c ≤ c') := by
  simp only [LE.le, lt_P, T.P.injEq, or_assoc, ← and_or_left]

theorem ge_P (h : a ≤ a') : P a Z Z ≤ P a' b c :=
  le_P.2 ((Nat.lt_or_eq_of_le h).imp id fun h => ⟨h, (Z_le b).imp id (⟨·, Z_le c⟩)⟩)

theorem lt_P1' (h : P a b c < P a b' Z) : b < b' :=
  (h.resolve_left (Nat.lt_irrefl _)).2.resolve_right fun h => not_lt_Z _ h.2

theorem idx_lt (h : P a b c < P a' Z Z) : a < a' :=
  h.resolve_right fun h => h.2.elim (not_lt_Z _) (not_lt_Z _ ·.2)

theorem P_M {l : Nat} : P a b c < M l ↔ a ≤ l := ⟨fun h => Nat.le_of_lt_succ (idx_lt h), fun h =>
    .inl (Nat.lt_succ_of_le h)⟩

theorem btw1 : ∀ {e}, P a b Z ≤ e → e ≤ P a b' Z → ∃ e1 e2, e = P a e1 e2 ∧ b ≤ e1 ∧ e1 ≤ b'
| Z, h, _ => (h.elim id nofun).elim
| P i e1 e2, h, h' => by
  rw [le_P] at h h'
  obtain h | ⟨rfl, h⟩ := h
  · exact absurd h (by omega)
  · exact ⟨e1, e2, rfl, h.imp id And.left, (h'.resolve_left (Nat.lt_irrefl _)).2.imp id And.left⟩

theorem btw2 : ∀ {e}, P a b c ≤ e → e ≤ P a b c' → ∃ e2, e = P a b e2 ∧ c ≤ e2 ∧ e2 ≤ c'
| Z, h, _ => (h.elim id nofun).elim
| P i e1 e2, h, h' => by
  rw [le_P] at h h'
  obtain h | ⟨rfl, h | ⟨rfl, h⟩⟩ := h
  · exact absurd h (by omega)
  · exact absurd_le h ((h'.resolve_left (Nat.lt_irrefl _)).2.imp id And.left)
  · exact ⟨e2, rfl, h, by simpa [irrefl] using h'⟩

end T

/-! ## 2. 標準形 -/

/-- `x` の各成分(添字が `m` 以下の部分項で、それより上の節の添字がすべて `m` より大きいもの)についての条件。
`φ` は、成分を `M m` に取り替えた項についての条件を文脈に沿って引き戻したもので、それが成り立つ成分だけを調べる。
成分 `w` は `c` を、`w` の中の成分は `S w` を満たすことを求める。 -/
def G (m : Nat) (β : T → Prop) : (T → Prop) → (T → T → Prop) → (T → Prop) → T → Prop
| _, _, _, Z => True
| c, S, φ, P i x y =>
  (m < i → G m β c S (fun t => φ (P i t Z)) x ∧ G m β c S (fun t => φ (P i x t)) y) ∧
  (i ≤ m → φ (M m) → G m β (S (P i x y)) (fun _ => S (P i x y)) (fun _ => True) y ∧
    (i = m → c (P i x y) ∧ G m β (S (P i x y)) (fun _ => S (P i x y)) β x))

abbrev Tt : T → Prop := fun _ => True
abbrev H (m : Nat) (β S φ : T → Prop) : T → Prop := G m β S (fun _ => S) φ
abbrev I (m : Nat) (β S : T → Prop) : T → Prop := G m β Tt (fun _ => S) Tt

/-- どの成分 `w` についても、`w` の中の成分がすべて `w` 未満であること。 -/
abbrev J (m : Nat) (β : T → Prop) : T → Prop := G m β Tt (fun w => (· < w)) Tt

def isNF : T → Prop
| Z => True
| P a b c => isNF b ∧ isNF c ∧ c < P a b c ∧ (∀ l, a < l → H l Tt (· < P l b Z) Tt b) ∧ J a (b < ·) b

instance decG {m : Nat} {β : T → Prop} [DecidablePred β] : ∀ (c : T → Prop) (S : T → T → Prop) (φ : T → Prop)
    [DecidablePred c] [∀ w, DecidablePred (S w)] [DecidablePred φ] x, Decidable (G m β c S φ x)
| _, _, _, _, _, _, Z => .isTrue trivial
| c, S, φ, _, _, _, P i x y =>
  have := decG (m := m) (β := β) c S (fun t => φ (P i t Z)) x
  have := decG (m := m) (β := β) c S (fun t => φ (P i x t)) y
  have := decG (m := m) (β := β) (S (P i x y)) (fun _ => S (P i x y)) (fun _ => True) y
  have := decG (m := m) (β := β) (S (P i x y)) (fun _ => S (P i x y)) β x
  inferInstanceAs (Decidable ((_ → _ ∧ _) ∧ (_ → _ → _ ∧ (_ → _ ∧ _))))

def T.size : T → Nat
| Z => 0
| P _ x y => size x + size y + 1

def Up (S : T → Prop) : Prop := ∀ s t, s ≤ t → S s → S t
def Dn (S : T → Prop) : Prop := ∀ s t, s ≤ t → S t → S s

namespace T

/-- `C` は添字が `l` 以上の節を通る文脈で、`x` は `C` に沿って下りると `κ` に着く。
`L` は `dom` が `Om l L` になるための条件を表す(不要なら `Z`)。 -/
inductive Fw (l : Nat) (L : T) : (T → T) → T → T → Prop where
| nil {κ} : Fw l L id κ κ
| c1 {a C x y κ} : l ≤ a → (a = l → L ≤ C (P l L Z)) → Fw l L C x κ → Fw l L (fun t => P a (C t) Z) (P a x y) κ
| c2 {a b C y κ} : l ≤ a → Fw l L C y κ → Fw l L (fun t => P a b (C t)) (P a b y) κ

variable {m l a : Nat} {β S c k φ : T → Prop} {L x x' κ b X p q : T} {C D : T → T}

theorem Up.top : Up Tt := fun _ _ _ _ => trivial
theorem Dn.top : Dn Tt := fun _ _ _ _ => trivial
theorem Dn.lt (t : T) : Dn (· < t) := fun _ _ => le_lt
theorem Up.and (s t : T) : Up fun u => s < u ∧ t < u := fun _ _ h k => ⟨lt_le k.1 h, lt_le k.2 h⟩
theorem Up.P1 (hφ : Up φ) : Up fun t => φ (P a t Z) := fun _ _ h => hφ _ _ (le_P1 h)
theorem Up.P2 (hφ : Up φ) : Up fun t => φ (P a b t) := fun _ _ h => hφ _ _ (le_P2 h)

theorem Fw.lt (h : Fw l L C x κ) (hX : κ < X) : x < C X := by
  induction h with
  | nil => exact hX
  | c1 _ _ _ ih => exact lt_P1 (ih hX)
  | c2 _ _ ih => exact lt_P2 (ih hX)

/-- 成分 `κ` では、`φ` は `φ (M m)` だけが効く。 -/
theorem G_M {S : T → T → Prop} (h : κ < M m) : G m β c S φ κ ↔ (φ (M m) → G m β c S Tt κ) := by
  cases κ with
  | Z => exact ⟨fun _ _ => trivial, fun _ => trivial⟩
  | P => have h := P_M.1 h; exact ⟨fun h1 h2 => ⟨(nn · h), fun hi _ => h1.2 hi h2⟩, fun h1 =>
      ⟨(nn · h), fun hi h2 => (h1 h2).2 hi trivial⟩⟩

theorem G_iff {S : T → T → Prop} : G m β c S φ x ↔
    ∀ C κ, Fw (m + 1) Z C x κ → κ < M m → φ (C (M m)) → G m β c S Tt κ := by
  refine ⟨fun h C κ hF hκ => ?_, fun h => ?_⟩
  · induction hF generalizing φ with
    | nil => exact (G_M hκ).1 h
    | c1 ha _ _ ih => exact ih (h.1 ha).1 hκ
    | c2 ha _ ih => exact ih (h.1 ha).2 hκ
  · induction x generalizing φ with
    | Z => trivial
    | P i x y ihx ihy =>
      exact ⟨fun hi => ⟨ihx fun C κ hF => h _ κ (.c1 hi (fun _ => Z_le _) hF), ihy fun C κ hF => h _ κ (.c2 hi hF)⟩,
        fun hi k => (h _ _ .nil (P_M.2 hi) k).2 hi trivial⟩

/-- `φ` は `x` より大きいところでだけ比べればよい。 -/
theorem G_mono {β' c' φ' : T → Prop} {S S' : T → T → Prop} (hc : ∀ t, c t → c' t) (hS : ∀ w t, S w t → S' w t)
    (hβ : ∀ t, β' t → β t) (hφ : ∀ t, x < t → φ' t → φ t) (h : G m β c S φ x) : G m β' c' S' φ' x := by
  induction x generalizing φ φ' c c' S S' with
  | Z => trivial
  | P i x y ihx ihy =>
    exact ⟨fun hi => ⟨ihx hc hS (fun _ h => hφ _ (lt_P1 h)) (h.1 hi).1,
      ihy hc hS (fun _ h => hφ _ (lt_P2 h)) (h.1 hi).2⟩,
      fun hi k => have ⟨h1, h2⟩ := h.2 hi (hφ _ (P_M.2 hi) k)
      ⟨ihy (hS _) (fun _ => hS _) (fun _ _ => id) h1, fun e =>
        ⟨hc _ (h2 e).1, ihx (hS _) (fun _ => hS _) (fun _ _ => hβ _) (h2 e).2⟩⟩⟩

theorem mono_β {S : T → T → Prop} {β' : T → Prop} (hβ : ∀ t, β' t → β t) : G m β c S φ x → G m β' c S φ x :=
  G_mono (fun _ => id) (fun _ _ => id) hβ fun _ _ => id

theorem mono_S {S S' : T → T → Prop} {c' : T → Prop} (hc : ∀ t, c t → c' t) (hS : ∀ w t, S w t → S' w t) :
    G m β c S φ x → G m β c' S' φ x := G_mono hc hS (fun _ => id) fun _ _ => id

/-- `x'` は、`x' ≤ e ≤ x` のどの `e` からも性質 `f` を受け継ぐ。 -/
def Tf (f : T → Prop) (x' x : T) : Prop := ∀ e, x' ≤ e → e ≤ x → f e → f x'

def Tr (m : Nat) (β S k : T → Prop) (x' x : T) : Prop := ∀ φ, Up φ → Tf (G m β k (fun _ => S) φ) x' x

theorem Tf.c1 {f : T → Prop} (h : ∀ e1 e2, x' ≤ e1 → e1 ≤ x → P a x' Z ≤ P a e1 e2 →
    P a e1 e2 ≤ P a x Z → f (P a e1 e2) → f (P a x' Z)) : Tf f (P a x' Z) (P a x Z) :=
  fun _ h1 h2 => have ⟨e1, e2, e, h3, h4⟩ := btw1 h1 h2; e ▸ h e1 e2 h3 h4 (e ▸ h1) (e ▸ h2)

theorem Tf.c2 {f : T → Prop} (h : ∀ e, x' ≤ e → e ≤ x → f (P a b e) → f (P a b x')) : Tf f (P a b x') (P a b x) :=
  fun _ h1 h2 => have ⟨e2, e, h3, h4⟩ := btw2 h1 h2; e ▸ h e2 h3 h4

theorem Tr.c1 (hk : Dn k) (h : m < a → Tr m β S k x' x) (h' : a = m → Tf (H m β S β) x' x) :
    Tr m β S k (P a x' Z) (P a x Z) :=
  fun _ hφ => .c1 fun e1 _ h1 h2 h3 _ g => ⟨fun hi => ⟨h hi _ hφ.P1 e1 h1 h2 (g.1 hi).1, trivial⟩,
    fun hi hM => ⟨trivial, fun e => have g := (g.2 hi hM).2 e; ⟨hk _ _ h3 g.1, h' e e1 h1 h2 g.2⟩⟩⟩

theorem Tr.c2 (hk : Dn k) (h : m < a → Tr m β S k x' x) (h' : a ≤ m → Tr m β S S x' x) :
    Tr m β S k (P a b x') (P a b x) :=
  fun _ hφ => .c2 fun e h1 h2 g => ⟨fun hi => ⟨(g.1 hi).1, h hi _ hφ.P2 e h1 h2 (g.1 hi).2⟩,
    fun hi hM => have ⟨g1, g2⟩ := g.2 hi hM
      ⟨h' hi _ .top e h1 h2 g1, fun e => ⟨hk _ _ (le_P2 h1) (g2 e).1, (g2 e).2⟩⟩⟩

/-- 中の成分が `w'` 未満であることは、`w' ≤ e` となる `e` についての同じ条件から従う。 -/
theorem self [DecidablePred β] {w' w e : T} (h : ∀ S, Dn S → (∀ z, z < w' → S z) → Tf (I m β S) w' w)
    (h1 : w' ≤ e) (h2 : e ≤ w) (hI : I m β (· < e) e) : I m β (· < w') w' := by
  refine Decidable.byContradiction fun hR => hR ?_
  have hd t (ht : t < e) (hI) : t < w' := (total t w').resolve_right fun hk =>
    hR (h _ (.lt _) (fun _ => id) t hk (.inl (lt_le ht h2)) hI)
  have Q x : ∀ {c c' φ}, (∀ t, c t → I m β (· < w') t → c' t) → G m β c (fun _ => (· < e)) φ x →
      G m β c' (fun _ => (· < w')) φ x := by
    induction x with
    | Z => exact fun _ _ => trivial
    | P i x y ihx ihy =>
      exact fun hc g => ⟨fun hi => ⟨ihx hc (g.1 hi).1, ihy hc (g.1 hi).2⟩, fun hi hM =>
        have ⟨h3, h4⟩ := g.2 hi hM
        have h3 := ihy hd h3
        ⟨h3, fun e' => have h5 := ihx hd (h4 e').2
          ⟨hc _ (h4 e').1 ⟨(nn · hi), fun _ _ => ⟨h3, fun _ => ⟨trivial, h5⟩⟩⟩, h5⟩⟩⟩
  exact Q w' (fun _ _ _ => trivial) (h _ (.lt e) (fun _ h => lt_le h h1) e h1 h2 hI)

theorem TJ.c1 [DecidablePred β] (h : m < a → Tf (J m β) x' x) (hT : a = m → ∀ S, Dn S →
    (∀ z, z < P a x' Z → S z) → Tf (H m β S β) x' x) : Tf (J m β) (P a x' Z) (P a x Z) :=
  .c1 fun e1 _ h1 h2 h3 h4 g => ⟨fun hi => ⟨h hi e1 h1 h2 (g.1 hi).1, trivial⟩, fun hi =>
    (self (fun _ hS hz => Tr.c1 .top (nn · hi) (hT · _ hS hz) _ .top) h3 h4 ⟨(nn · hi), fun _ => g.2 hi⟩).2 hi⟩

theorem TJ.c2 [DecidablePred β] (h : m < a → Tf (J m β) x' x) (hT : a ≤ m → ∀ S, Dn S → Tr m β S S x' x) :
    Tf (J m β) (P a b x') (P a b x) :=
  .c2 fun e h1 h2 g => ⟨fun hi => ⟨(g.1 hi).1, h hi e h1 h2 (g.1 hi).2⟩, fun hi =>
    (self (fun _ hS _ => Tr.c2 .top (nn · hi) (fun _ => hT hi _ hS) _ .top) (le_P2 h1) (le_P2 h2)
      ⟨(nn · hi), fun _ => g.2 hi⟩).2 hi⟩

/-- 文脈 `C` 自身に沿う道。 -/
abbrev Cx (l : Nat) (L : T) (C : T → T) : Prop := ∀ X, Fw l L C (C X) X

theorem Fw.at (h : Fw l L C p q) : Cx l L C := fun X => by
  induction h with
  | nil => exact .nil
  | c1 h h' _ ih => exact .c1 h h' ih
  | c2 h _ ih => exact .c2 h ih

theorem Cx.mono (h : Cx l L C) (hx : x' < x) : C x' < C x := (h x').lt hx

theorem Tr.cxk (hC : Fw l L C p q) (hβ : Up β) (hS : Dn S) (h : Tr m β S S x' x) : ∀ {k}, Dn k →
    Tr m β S k x' x → Tr m β S k (C x') (C x) := by
  induction hC with
  | nil => exact fun _ => id
  | c1 _ _ _ ih => exact fun hk h' => .c1 hk (fun _ => ih hk h') fun _ => ih hS h _ hβ
  | c2 _ _ ih => exact fun hk h' => .c2 hk (fun _ => ih hk h') fun _ => ih hS h

theorem Tr.cx (hC : Fw l L C p q) (hβ : Up β) (hS : Dn S) (h : Tr m β S S x' x) : Tr m β S S (C x') (C x) :=
  .cxk hC hβ hS h hS h

theorem TJ.cx [DecidablePred β] (hC : Fw l L C p q) (hβ : Up β) (h : Tf (J m β) x' x)
    (hT : l ≤ m → ∀ S, Dn S → Tr m β S S x' x) : Tf (J m β) (C x') (C x) := by
  induction hC with
  | nil => exact h
  | c1 h1 _ hC ih => exact TJ.c1 (fun _ => ih) fun e S hS _ => Tr.cx hC hβ hS (hT (e ▸ h1) S hS) _ hβ
  | c2 h1 hC ih => exact TJ.c2 (fun _ => ih) fun h2 S hS => .cx hC hβ hS (hT (Nat.le_trans h1 h2) S hS)

end T

namespace T

variable {m l a : Nat} {β S c φ : T → Prop} {L x κ X : T} {C E : T → T}

theorem Fw.size_le (h : Fw l L C x κ) : size κ ≤ size x := by
  induction h with
  | nil => exact .refl
  | c1 _ _ _ ih | c2 _ _ ih => exact Nat.le_trans ih (by simp only [size]; omega)

theorem Fw.nf (h : Fw l L C x κ) : isNF x → isNF κ := by
  induction h with
  | nil => exact id
  | c1 _ _ _ ih => exact fun h => ih h.1
  | c2 _ _ ih => exact fun h => ih h.2.1

/-- 文脈をつなぐ。 -/
theorem Fw.join {l' z} (hC : Fw l' L C x κ) (h : l ≤ l') (hE : Fw l Z E κ z) : Fw l Z (fun t => C (E t)) x z := by
  induction hC with
  | nil => exact hE
  | c1 ha _ _ ih => exact .c1 (Nat.le_trans h ha) (fun _ => Z_le _) (ih hE)
  | c2 ha _ ih => exact .c2 (Nat.le_trans h ha) (ih hE)

/-- 文脈 `C` に沿って下りた先 `κ` も、`C (M l)` で条件が効くなら `x` の条件を受け継ぐ。 -/
theorem Fw.path {l'} (hF : Fw l' L C x κ) (hl : l ≤ l') (hβ : Up β) (hL : l' = l → β L) (hκ : κ < M l) :
    ∀ {φ}, Up φ → φ (C (M l)) → H l β S φ x → H l β S Tt κ := by
  have h1 {b c φ} (hφ : Up φ) (h : φ (P l b c)) : φ (M l) := hφ (P l b c) _ (.inl (.inl .refl)) h
  induction hF with
  | nil => intro _ _ h g; exact (G_M hκ).1 g h
  | c1 ha hLa hF ih =>
    intro φ hφ hM g
    obtain h | rfl := Nat.lt_or_eq_of_le (Nat.le_trans hl ha)
    · exact ih hκ hφ.P1 hM (g.1 h).1
    · obtain rfl := Nat.le_antisymm ha hl
      exact ih hκ hβ (hβ _ _ (.inl (le_lt (hLa rfl) (hF.at.mono (.inl .refl)))) (hL rfl))
        ((g.2 .refl (h1 hφ hM)).2 rfl).2
  | c2 ha _ ih =>
    intro φ hφ hM g
    obtain h | rfl := Nat.lt_or_eq_of_le (Nat.le_trans hl ha)
    · exact ih hκ hφ.P2 hM (g.1 h).2
    · exact ih hκ .top trivial (g.2 .refl (h1 hφ hM)).1

/-- 成分 `κ` では、`J` は中の成分が `κ` 未満であることに等しい。 -/
theorem J_M (h : κ < M m) : J m β κ ↔ I m β (· < κ) κ := by
  cases κ with
  | Z => exact .rfl
  | P => have h := P_M.1 h; exact ⟨fun h1 => ⟨(nn · h), h1.2⟩, fun h1 => ⟨(nn · h), h1.2⟩⟩

theorem G_c {c'} {S : T → T → Prop} (h : κ < M m) (hc : c' κ) (g : G m β c S Tt κ) : G m β c' S Tt κ := by
  cases κ with
  | Z => trivial
  | P => exact ⟨(nn · (P_M.1 h)), fun hi _ => ⟨(g.2 hi trivial).1, fun e => ⟨hc, ((g.2 hi trivial).2 e).2⟩⟩⟩

theorem J_leaf (h : J m β x) (hF : Fw (m + 1) Z C x κ) (hκ : κ < M m) : H m β (· ≤ κ) Tt κ :=
  G_c hκ (.inr rfl) (mono_S (fun _ => id) (fun _ _ => .inl) ((J_M hκ).1 (G_iff.1 h _ _ hF hκ trivial)))

theorem idx_eq : ∀ {ε}, P l Z Z ≤ ε → ε < M l → ∃ x y, ε = P l x y
| Z, h, _ => (h.elim id nofun).elim
| P i x y, h, h' => by
  obtain h | h := le_P.1 h
  · exact nn h (P_M.1 h')
  · exact ⟨x, y, by rw [h.1]⟩

end T

/-! ## 3. 整礎性 -/

namespace T

/-- 上限を並べたパラメータ。 -/
abbrev Ix := Nat → T

def le (i j : Ix) : Prop := ∀ n, i n ≤ j n

abbrev Fd := Ix → T → Prop

variable {X Y : Fd} {i j k : Ix} {x y r : T} {n : Nat}

theorem le.refl (i : Ix) : le i i := fun _ => .inr rfl

theorem le.trans (h : le i j) (h' : le j k) : le i k := fun n => le_le (h n) (h' n)

/-- `X` の中を下る列についての到達可能性。 -/
inductive At (X : Fd) : Ix → T → Prop where
| intro {i : Ix} {x : T} : (∀ j y, le j i → X j y → y < x → At X j y) → At X i x

def WF (X : Fd) : Prop := ∀ i x, At X i x

theorem At.sub (a : At X i x) (f : ∀ j y, le j i → y < x → Y j y → X j y) : At Y i x := by
  induction a with
  | intro _ ih =>
    exact .intro fun j y h d l => ih j y h (f j y h l d) l fun _ _ h' l' => f _ _ (h'.trans h) (T.trans l' l)

theorem WF.union (h : WF X) (k : WF Y) : WF fun i t => X i t ∨ Y i t := by
  intro i x
  induction h i x with
  | @intro i x _ ih =>
    suffices H : ∀ j y, At Y j y → le j i → y ≤ x → At (fun j t => X j t ∨ Y j t) j y from H i x (k i x) (.refl i)
      (.inr rfl)
    intro j y a
    induction a with
    | intro _ iz =>
      exact fun h' l' => .intro fun l z hl d lz => d.elim
        (ih l z (hl.trans h') · (lt_le lz l')) (iz l z hl · lz (hl.trans h') (.inl (lt_le lz l')))

/-- `F P i x` が `x` 未満の `P` だけで決まること。このとき不動点が選択なしに作れる。 -/
def Loc (F : Fd → Fd) : Prop := ∀ P Q i x, (∀ j y, le j i → y < x → (P j y ↔ Q j y)) → F P i x → F Q i x

def Cert (F : Fd → Fd) (i : Ix) (x : T) : Prop :=
  ∃ P, WF P ∧ (∀ j y, le j i → y < x → (P j y ↔ F P j y)) ∧ F P i x

variable {F : Fd → Fd}

theorem Loc.eq (l : Loc F) (h : WF X) (p : ∀ j y, le j i → y < x → (X j y ↔ F X j y)) (ji : le j i) (yx : y < x) :
    X j y ↔ Cert F j y := by
  constructor
  · exact fun d => ⟨X, h, fun _ _ kj zy => p _ _ (kj.trans ji) (T.trans zy yx), (p _ _ ji yx).1 d⟩
  rintro ⟨Y, k, q, d⟩
  refine (p _ _ ji yx).2 (l Y X j y (fun m z => ?_) d)
  induction h.union k m z with
  | @intro m z _ ih =>
    intro mj zy
    have e a w am wz := fun d => ih a w am d wz (am.trans mj) (T.trans wz zy)
    rw [p m z (mj.trans ji) (T.trans zy yx), q m z mj zy]
    exact ⟨l _ _ _ _ fun a w am wz => ⟨fun u => (e a w am wz (.inr u)).1 u, fun v => (e a w am wz (.inl v)).2 v⟩,
      l _ _ _ _ fun a w am wz => ⟨fun u => (e a w am wz (.inl u)).2 u, fun v => (e a w am wz (.inr v)).1 v⟩⟩

theorem Loc.wf (l : Loc F) : WF (Cert F) := fun _ _ => .intro fun j y _ ⟨_, h, p, _⟩ _ =>
  (h j y).sub fun _ _ kj zy => (l.eq h p kj zy).2

theorem Loc.out (l : Loc F) : Cert F i x → F (Cert F) i x :=
  fun ⟨u, h, p, e⟩ => l u _ i x (fun _ _ => l.eq h p) e

theorem Loc.cert (l : Loc F) (a : At (F (Cert F)) i x) : F (Cert F) i x → Cert F i x := by
  induction a with
  | intro _ ih => exact fun d => ⟨_, l.wf, fun j y h yx => ⟨l.out, fun e => ih j y h e yx e⟩, d⟩

/-- レベル `n` 未満の成分がすべて `S` に入ること。 -/
def Leaves (n : Nat) (S : T → Prop) (t : T) : Prop := ∀ {C w}, Fw n Z C t w → w < P n Z Z → S w

def Param (n : Nat) (X : Fd) (i : Ix) (t : T) : Prop :=
  isNF t ∧ (∀ k, n ≤ k → H k Tt (· < P k t Z) Tt t) ∧ Leaves n (X i) t

def Uniform (n : Nat) (t : T) : Prop := ∀ Y, WF Y → ∀ j, At (Param n Y) j t

/-- 木を低い項や認証済みの項で打ち切る。検査 `K` は展開した節だけに課す。 -/
inductive Tree (n : Nat) (B S K : T → Prop) : T → Prop where
| base {t} : t < P n Z Z → B t → Tree n B S K t
| stop {t} : S t → Tree n B S K t
| node {b c} : isNF (P n b c) → Uniform (n + 1) b → K (P n b c) → Leaves (n + 1) (Tree n B S K) b → Tree n B S K c →
    Tree n B S K (P n b c)

variable {B S K S' K' : T → Prop}

theorem Tree.map (h : Tree n B S K x) (s : ∀ t, S t → Tree n B S' K' t) (k : ∀ t, K t → K' t) :
    Tree n B S' K' x := by
  induction h with
  | base l d => exact .base l d
  | stop d => exact s _ d
  | node d a ck _ _ il ic => exact .node d a (k _ ck) il ic

abbrev Test (n : Nat) (X C : Fd) (i : Ix) (w : T) : Prop := Tree n (X i) (C i) (· ≤ w) w

def cut (C : Fd) (r : T) : Fd := fun j z => C j z ∧ z < r

abbrev Cover (n : Nat) (X C : Fd) (r : T) (i : Ix) : T → Prop := Tree n (X i) (cut C r i) (At (Test n X (cut C r)) i)

abbrev Cn (n : Nat) (X : Fd) : Fd := Cert fun C i r => Cover n X C r i r

theorem Test.map (h : Test n X Y i x) {D : Fd} (f : ∀ t, Y i t → D i t) : Test n X D i x :=
  Tree.map h (fun _ d => .stop (f _ d)) fun _ => id

theorem loc (n : Nat) (X : Fd) : Loc fun C i r => Cover n X C r i r := fun _ _ i _ e h =>
  Tree.map h (fun z a => .stop ⟨(e i z (.refl i) a.2).1 a.1, a.2⟩) fun _ a =>
    a.sub fun k _ ki _ d => Test.map d fun w b => ⟨(e k w ki b.2).2 b.1, b.2⟩

/-- 上限 `r` を下げたら、`r` 未満でなくなった停止点を再展開する。 -/
theorem expand (r : T) (d : Cn n X i x) : Cover n X (Cn n X) r i x := by
  induction (loc n X).wf i x with
  | @intro j y _ ih =>
    obtain yr | ry := total y r
    · exact .stop ⟨d, yr⟩
    · exact Tree.map ((loc n X).out d) (fun w e => ih j w (.refl j) e.1 e.2 e.1)
        fun _ a => a.sub fun _ _ _ _ t => Test.map t fun _ z => ⟨z.1, lt_le z.2 ry⟩

theorem chosen (h : Cover n X (Cn n X) r i x) (le : x ≤ r) : Cover n X (Cn n X) x i x :=
  h.map (fun _ z => expand _ z.1) fun _ a => a.sub fun _ _ _ _ t => Test.map t fun _ z => ⟨z.1, lt_le z.2 le⟩

/-- 上限をパラメータに加えた集合。 -/
def Input (n : Nat) (X : Fd) : Fd := fun p w => Cn n X (p ∘ .succ) w ∨
  Test n X (cut (Cn n X) (p 0)) (p ∘ .succ) w ∧ At (Test n X (cut (Cn n X) (p 0))) (p ∘ .succ) w

theorem input_wf (n : Nat) (X : Fd) : WF (Input n X) := by
  have lift (Y : Fd) i w (a : At Y i w) : ∀ p, i = p ∘ .succ → At (fun p t => Y (p ∘ .succ) t) p w := by
    induction a with
    | intro _ ih => exact fun p e => .intro fun q t h d l => ih _ _ (e ▸ fun n => h (n + 1)) d l q rfl
  refine WF.union (X := fun p t => Cn n X (p ∘ .succ) t) (fun p t => lift _ _ _ ((loc n X).wf _ t) p rfl) ?_
  exact fun p w => .intro fun q t _ ⟨_, a⟩ _ => (lift _ _ _ a q rfl).sub fun _ _ h _ d =>
    Test.map d.1 fun _ z => ⟨z.1, lt_le z.2 (h 0)⟩

/-- 同じレベルの和。各項の引数の葉だけを、その項を上限として検査する。 -/
inductive Stage (n : Nat) (X : Fd) (i : Ix) : T → Prop where
| base {t} : t < P n Z Z → X i t → Stage n X i t
| node {b c} : isNF (P n b c) → Uniform (n + 1) b → Leaves (n + 1) (Cover n X (Cn n X) (P n b c) i) b →
    Stage n X i c →
    Stage n X i (P n b c)

theorem stage : ∀ {x}, Cover n X (Cn n X) x i x → Stage n X i x := by
  intro x
  induction x with
  | Z => exact fun d => by cases d with
    | base l a => exact .base l a
    | stop a => exact (irrefl _ a.2).elim
  | P a b c _ ih => exact fun d => by cases d with
    | base l a => exact .base l a
    | stop a => exact (irrefl _ a.2).elim
    | node hs hu _ hl hc => exact .node hs hu hl (ih (chosen hc (.inl hs.2.2.1)))

theorem certify (a : At (Stage n X) i x) (d : Cover n X (Cn n X) x i x) : Cn n X i x :=
  (loc n X).cert (a.sub fun _ _ _ _ => stage) d

theorem base_at (h : WF X) (l : x < P n Z Z) : At (Stage n X) i x :=
  (h i x).sub fun _ _ _ yx d => by
    cases d with
    | base _ e => exact e
    | node => exact nn (idx_lt (T.trans yx l)) .refl

end T

namespace T

variable {X : Fd} {i : Ix} {x : T} {n : Nat} {B S K : T → Prop}

/-- `x` の添字はすべて `top x` 未満。 -/
def top : T → Nat
| Z => 0
| P a b c => max (a + 1) (max (top b) (top c))

theorem top_lt {n} : ∀ {x}, top x ≤ n → x < P n Z Z
| Z, _ => trivial
| P _ _ _, h => .inl (Nat.le_trans (Nat.le_max_left _ _) h)

/-- 標準形の条件から、展開した節はすべて上限 `w` 以下になる。 -/
theorem conv {b w : T} {N} (hS : ∀ k s, size (P n k s) ≤ N → k < b → Tree n B S K (P n k s) → S (P n k s))
    (d : Tree n B S K x) : size x ≤ N → H n (b < ·) (· ≤ w) Tt x → Tree n B S (· ≤ w) x := by
  induction d with
  | base l a => exact fun _ _ => .base l a
  | stop a => exact fun _ _ => .stop a
  | @node k s hs ha ck hl ht il it =>
    intro hN hG
    have ⟨h1, h2⟩ := hG.2 .refl trivial
    obtain h | h := total k b
    · exact .stop (hS k s hN h (.node hs ha ck hl ht))
    · simp only [size] at hN
      exact .node hs ha (h2 rfl).1 (fun hF hκ => il hF hκ (by have := hF.size_le; omega)
        (G_iff.1 (h2 rfl).2 _ _ hF hκ (le_lt h (hF.lt hκ)))) (it (by omega) h1)

def Args (n : Nat) (X : Fd) (i : Ix) (t : T) : Prop := Uniform (n + 1) t ∧ Param (n + 1) X i t

theorem args_wf (n : Nat) (h : WF X) : WF (Args n X) := fun _ _ => .intro fun j _ _ d _ =>
  (d.1 X h j).sub fun _ _ _ _ e => e.2

def cons (r : T) (i : Ix) : Ix
| 0 => r
| n + 1 => i n

/-- 引数の上限、部分項の大きさ、同じ引数をもつ項の末尾の順に帰納する。 -/
theorem stage_wf (n : Nat) (h : WF X) : WF (Stage n X) := by
  suffices ∀ p b i t, le i (p ∘ .succ) → Stage n X i t → t ≤ p 0 → t < P n b Z → At (Stage n X) i t from
    fun i x => .intro fun j y _ d _ => by
      cases d with
      | base l => exact base_at h l
      | @node u v hs a hl hv =>
        exact this (cons (P n u v) j) _ j _ (.refl j) (.node hs a hl hv) (.inr rfl) (lt_P1 (top_lt .refl))
  intro p b
  induction args_wf n (input_wf n X) p b with
  | @intro p b _ ih =>
    intro i t ip
    induction t using WellFounded.induction (measure size).wf with
    | h t it =>
      intro d tr lt
      cases d with
      | base l => exact base_at h l
      | @node u v hs ha hl hv =>
        have ub := lt_P1' lt
        have arg : Args n (Input n X) (cons (P n u v) i) u := by
          refine ⟨ha, hs.1, hs.2.2.2.1, fun hF hw => ?_⟩
          have d := hl hF hw
          cases d with
          | base l e => exact .inl (certify (base_at h l) (.base l e))
          | stop e => exact .inl e.1
          | node hs' ha' e hl' hc' =>
            refine .inr ⟨conv (b := u) ?_ (.node hs' ha' e hl' hc') .refl ?_, e⟩
            · intro k s hN hk d
              have l : P n k s < P n u v := lt_P1 hk
              have e := chosen d (.inl l)
              have := hF.size_le
              exact ⟨certify (it _ (show size _ < size _ by simp only [size] at *; omega) (stage e)
                (.inl (lt_le l tr)) (T.trans l lt)) e, l⟩
            · exact J_leaf hs.2.2.2.2 hF hw
        have av := it v (show size _ < size _ by simp only [size]; omega) hv (.inl (lt_le hs.2.2.1 tr))
          (T.trans hs.2.2.1 lt)
        suffices H : ∀ j z, At (Stage n X) j z → le j i → At (Stage n X) j (P n u z) from H i v av (.refl i)
        intro j z a
        induction a with
        | @intro j z _ iz =>
          refine fun ji => .intro fun k y kj dy yz => ?_
          have ki := kj.trans ji
          cases dy with
          | base l => exact base_at h l
          | @node a c s e l t =>
            obtain f | ⟨_, f | ⟨rfl, f⟩⟩ := lt_P.1 yz
            · exact nn f .refl
            · exact ih _ u (fun | 0 => tr | m + 1 => ip m) arg ub k _ ki (.node s e l t) (.inl (lt_P1 f)) (lt_P1 f)
            · exact iz k c kj t f ki

/-- `Stage` 上の帰納法で、上限なしの停止点を許した `Test` にも整礎性を移す。 -/
theorem test_wf (n : Nat) (h : WF X) : WF (Test n X (Cn n X)) := by
  have wf := stage_wf n h
  intro i x
  induction wf i x with
  | @intro i x _ ih =>
    refine .intro fun j y ji d lt => ?_
    suffices ∀ t, Tree n (X j) (Cn n X j) (· ≤ y) t → Stage n X j t ∧ Cn n X j t from ih j y ji (this _ d).1 lt
    intro t ht
    induction ht with
    | base l a => exact ⟨.base l a, certify (wf _ _) (.base l a)⟩
    | stop e => exact ⟨stage ((loc n X).out e), e⟩
    | @node b c hs hu le _ _ il ic =>
      have hl : Leaves (n + 1) (Cover n X (Cn n X) (P n b c) j) b := fun hF hw => expand _ (il hF hw).2
      have db := Stage.node hs hu hl ic.1
      exact ⟨db, certify (wf _ _) (.node hs hu ((ih j _ ji db (le_lt le lt)).sub fun _ _ _ _ t =>
        Test.map t fun _ z => z.1) hl (expand _ ic.2))⟩

/-- 引数の一様な整礎性から、レベル `n` の項の認証を得る。 -/
theorem collect (h : WF X) : ∀ N {y}, size y < N → isNF y → y < M n →
    (∀ {C w}, Fw n Z C y w → (w < P n Z Z → X i w) ∧ ∀ u v, w = P n u v → Uniform (n + 1) u) → Cn n X i y
| 0, _, h, _, _, _ => nomatch h
| N + 1, y, hs, hN, hy, hl => by
  apply certify (stage_wf n h i y)
  obtain h1 | h1 := total y (P n Z Z)
  · exact .base h1 ((hl .nil).1 h1)
  obtain ⟨b, c, rfl⟩ := idx_eq h1 hy
  simp only [size] at hs
  refine .node hN ((hl .nil).2 _ _ rfl) ((test_wf n h i _).sub fun _ _ _ _ t => Test.map t fun _ z => z.1)
    (fun hF hw => expand _ (collect h N (by have := hF.size_le; omega) (hF.nf hN.1) hw
      fun hD => hl (.c1 .refl (fun _ => Z_le _) (hF.join n.le_succ hD))))
    (expand _ (collect h N (by omega) hN.2.1 (T.trans hN.2.2.1 hy) fun hD => hl (.c2 .refl hD)))

theorem At.down {x y} (h : At X i x) (l : y < x) : At X i y := by
  cases h with | intro h => exact .intro fun j z a d b => h j z a d (T.trans b l)

/-- 上限 `x` の先頭より高いレベルから降りる。 -/
theorem lower_uniform (a : Uniform (n + 1) x) : Uniform n x := fun Y h i =>
  (a _ (loc n Y).wf i).sub fun j y _ lt d => ⟨d.1, fun k hk => d.2.1 k (Nat.le_of_succ_le hk), fun r l =>
    collect h _ .refl (r.nf d.1) l fun hD => ⟨d.2.2 (r.join n.le_succ hD), fun u v e S hS k => by
        subst e
        have h1 := (r.join n.le_succ hD).path .refl .top (fun _ => trivial) (.inl .refl) .top trivial (d.2.1 n .refl)
        have h1 := h1.2 .refl trivial
        exact (a S hS k).down (T.trans (lt_P1' (h1.2 rfl).1) lt)⟩⟩

theorem uniform (n : Nat) (t : T) : Uniform n t := by
  have H : ∀ k, Uniform (n + k) t → Uniform n t := fun k => by
    induction k with
    | zero => exact id
    | succ k ih => exact fun a => ih (lower_uniform a)
  exact H (top t) fun Y h j => (h j t).sub fun _ _ _ lt d => d.2.2 .nil (T.trans lt (top_lt (Nat.le_add_left ..)))

theorem nf_wf (x : T) : At (fun _ => isNF) (fun _ => Z) x := by
  have H : ∀ n, WF fun _ s => isNF s ∧ s < P n Z Z := by
    intro n
    induction n with
    | zero => exact fun _ _ => .intro fun _ y _ h _ => .intro fun _ _ _ _ h' => match y, h.2, h' with
      | Z, _, h => (not_lt_Z _ h).elim
      | P _ _ _, h, _ => nomatch idx_lt h
    | succ n ih =>
      exact fun i t => ((loc n _).wf i t).sub fun _ _ _ _ d =>
        collect ih _ .refl d.1 d.2 fun e => ⟨(⟨e.nf d.1, ·⟩), fun _ _ _ => uniform _ _⟩
  exact (H _ _ x).sub fun _ _ _ lt d => ⟨d, T.trans lt (top_lt .refl)⟩

end T

/-! ## 4. 基本列と標準形 -/

namespace T

variable {m l a : Nat} {β S c k φ : T → Prop} {L x κ κ' b X u s w p q : T} {C D g h K : T → T}

theorem Fw.btw {k} (h : Fw l L C x κ) : x ≤ k → k ≤ C X →
    ∃ κ', Fw l L C k κ' ∧ κ ≤ κ' ∧ κ' ≤ X ∧ (k < C X → κ' < X) := by
  induction h generalizing k with
  | nil => exact fun h h' => ⟨k, .nil, h, h', id⟩
  | c1 ha hL _ ih =>
    intro h1 h2
    obtain ⟨e1, e2, rfl, h3, h4⟩ := btw1 (le_le (le_P2 (Z_le _)) h1) h2
    exact (ih h3 h4).imp fun _ => .imp (.c1 ha hL) (.imp id (.imp id fun h h' => h (lt_P1' h')))
  | c2 ha _ ih =>
    intro h1 h2
    obtain ⟨e2, rfl, h3, h4⟩ := btw2 h1 h2
    exact (ih h3 h4).imp fun _ => .imp (.c2 ha) (.imp id (.imp id fun h h' => h (by simpa [lt_P, irrefl] using h')))

theorem Fw.ge (h : Fw l L C x κ) (hκ : P l Z Z ≤ κ) : P l Z Z ≤ x := by
  cases h with
  | nil => exact hκ
  | c1 h | c2 h => exact ge_P h

/-- 二つの文脈 `C`, `D` は、`D` が `C` の先へ続くか、途中で左へ分かれる。 -/
theorem split {l' L'} (hC : Fw l L C u κ) (h0 : κ' ≠ Z) (hl : κ' < P l Z Z) : Fw l' L' D (C X) κ' →
    (∃ D', D = (fun t => C (D' t)) ∧ Fw l' L' D' X κ') ∨ Fw l' L' D u κ' ∧ ∀ r Y, κ' < Y → C r < D Y := by
  induction hC generalizing D with intro hD
  | nil => exact .inl ⟨D, rfl, hD⟩
  | c1 ha _ _ ih =>
    cases hD with
    | nil => exact nn (idx_lt hl) ha
    | c1 h h' hD =>
      obtain ⟨D', rfl, h1⟩ | ⟨h1, h2⟩ := ih hD
      · exact .inl ⟨D', rfl, h1⟩
      · exact .inr ⟨.c1 h h' h1, fun r Y hY => lt_P1 (h2 r Y hY)⟩
    | c2 _ hD => cases hD; exact (h0 rfl).elim
  | c2 ha _ ih =>
    cases hD with
    | nil => exact nn (idx_lt hl) ha
    | c1 h h' hD => exact .inr ⟨.c1 h h' hD, fun r Y hY => lt_P1 (hD.lt hY)⟩
    | c2 h hD =>
      obtain ⟨D', rfl, h1⟩ | ⟨h1, h2⟩ := ih hD
      · exact .inl ⟨D', rfl, h1⟩
      · exact .inr ⟨.c2 h h1, fun r Y hY => lt_P2 (h2 r Y hY)⟩

/-- 上端 `C (M m)` の成分はもとの項の成分。 -/
theorem Fw.cap {L'} (hC : Fw (m + 1) L C u κ) (h0 : κ' ≠ Z) (h : κ' < M m) (hD : Fw (m + 1) L' D (C (M m)) κ') :
    Fw (m + 1) L' D u κ' := by
  obtain ⟨D', _, hD⟩ | hD := split hC h0 h hD
  · cases hD with
    | nil => exact absurd_le h (.inr rfl)
    | c1 _ _ h | c2 _ h => cases h; exact (h0 rfl).elim
  · exact hD.1

/-- しきい値を `c` まで下げるための条件。 -/
def Cl (m : Nat) (c : T) (S Γ : T → Prop) : Prop := (∃ γ, Γ γ) ∧ ∀ u C κ γ, isNF u → J m (u < ·) u →
  Fw (m + 1) Z C u κ → κ ≠ Z → κ < M m → c < C (M m) → Γ γ → C (M m) ≤ γ →
  H m (fun t => γ < t ∧ c < t) S (fun t => γ < t ∧ c < t) u → Γ u

theorem I_low {c : T} : ∀ n {κ Γ k}, size κ ≤ n → isNF κ → κ < M m → Cl m c S Γ →
    (∀ γ, Γ γ → G m (fun t => γ < t ∧ c < t) k (fun _ => S) Tt κ) → G m (c < ·) k (fun _ => S) Tt κ
| _, Z, _, _, _, _, _, _, _ => trivial
| n + 1, P i x y, Γ, _, hs, hN, hκ, hΓ, h => by
  have hi := P_M.1 hκ
  have h γ hγ := (h γ hγ).2 hi trivial
  simp only [size] at hs
  have ⟨γ0, h0⟩ := hΓ.1
  refine ⟨(nn · hi), fun _ _ => ⟨I_low n (by omega) hN.2.1 (trans hN.2.2.1 hκ) hΓ fun γ hγ => (h γ hγ).1, fun e =>
    ⟨((h γ0 h0).2 e).1, G_iff.2 fun C κ hF hκ hL => if hZ : κ = Z then hZ ▸ trivial else ?_⟩⟩⟩
  have hx := fun γ hγ => ((h γ hγ).2 e).2
  have ⟨γ1, h1⟩ : ∃ γ, Γ γ ∧ γ < C (M m) := (total γ0 (C (M m))).elim (⟨γ0, h0, ·⟩) fun h =>
    ⟨x, hΓ.2 x C κ γ0 hN.1 (e ▸ hN.2.2.2.2) hF hZ hκ hL h0 h (hx γ0 h0), hF.lt hκ⟩
  have := hF.size_le
  exact I_low n (Γ := fun γ => Γ γ ∧ γ < C (M m)) (by omega) (hF.nf hN.1) hκ
    ⟨⟨γ1, h1⟩, fun u C' κ' γ h1 h2 h3 h0 h4 h5 h6 h7 h8 =>
      ⟨hΓ.2 u C' κ' γ h1 h2 h3 h0 h4 h5 h6.1 h7 h8, trans (h3.lt h4) (le_lt h7 h6.2)⟩⟩
    fun γ hγ => G_iff.1 (hx γ hγ.1) C κ hF hκ ⟨hγ.2, hL⟩

/-- 引数を `b` から小さい `b'` に取り替えたときの `J`。 -/
theorem J_low {b'} (hb : isNF b') (hlt : b' < b) (h : J a (b < ·) b)
    (hT : ∀ γ, Tf (J a fun t => γ < t ∧ b' < t) b' b) : J a (b' < ·) b' := by
  have good u e (h1 : b' ≤ e) (h2 : e ≤ b) (h : J a (u < ·) e) := hT u e h1 h2 (mono_β (fun _ => And.left) h)
  refine G_iff.2 fun C w hF hw _ => (J_M hw).2 <| I_low _ .refl (hF.nf hb) hw
    (Γ := fun γ => γ ≤ b ∧ J a (fun t => γ < t ∧ b' < t) b') ⟨⟨b, .inr rfl, good b b (.inl hlt) (.inr rfl) h⟩, ?_⟩
    fun γ hγ => (J_M hw).1 (G_iff.1 hγ.2 C w hF hw trivial)
  intro u C' κ γ _ hJ hF _ hκ hL hγ hle _
  have hle := le_le hle hγ.1
  exact ⟨.inl (lt_le (hF.lt hκ) hle), good u _ (.inl hL) hle (G_iff.2 fun D κ' hD hκ' _ =>
    if h0 : κ' = Z then h0 ▸ trivial else G_iff.1 hJ D κ' (hF.cap h0 hκ' hD) hκ' trivial)⟩

/-- `P l x Z ≤ κ` なら、`x ≤ k < b < C (M l)` となる `k` は成分を通っていくらでも小さくなる。 -/
theorem no_desc (hF : Fw (l + 1) Z C x κ) (hL : b < C (M l)) (hx : P l x Z ≤ κ) :
    ∀ n {k}, size k < n → H l Tt (· < P l b Z) Tt k → x ≤ k → ¬ k < b
| 0, _, h, _, _ => nomatch h
| n + 1, k, hs, h, h1 => fun h2 => by
  obtain ⟨κ', hF', h3, _, h4⟩ := hF.btw h1 (.inl (trans h2 hL))
  have h4 := h4 (trans h2 hL)
  have hs' := hF'.size_le
  have h := G_iff.1 h _ _ hF' h4 trivial
  have h3 := le_le hx h3
  cases κ' with
  | Z => exact (h3.elim id nofun).elim
  | P i k' y =>
    obtain h7 | ⟨rfl, h7⟩ := le_P.1 h3
    · exact nn h7 (P_M.1 h4)
    have ⟨h5, h6⟩ := (h.2 .refl trivial).2 rfl
    exact no_desc hF hL hx n (by simp only [size] at hs'; omega) h6 (h7.imp id And.left) (lt_P1' h5)

theorem I_good : ∀ n {κ k q}, size κ ≤ n → isNF κ → κ < M l → H l Tt (· < P l b Z) Tt κ → k κ → κ ≤ q →
    G l (b < ·) k (fun _ => (· < q)) Tt κ
| _, Z, _, _, _, _, _, _, _, _ => trivial
| n + 1, P i x y, k, q, hs, hN, hκ, h, hk, hq => by
  simp only [size] at hs
  have hi := P_M.1 hκ
  have hy := lt_le hN.2.2.1 hq
  have ⟨h1, h2⟩ := h.2 hi trivial
  refine ⟨(nn · hi), fun _ _ => ⟨I_good n (by omega) hN.2.1 (trans hN.2.2.1 hκ) h1 hy (.inl hy), fun e =>
    ⟨hk, G_iff.2 fun C κ' hF hκ' hL => ?_⟩⟩⟩
  subst i
  have ⟨h2, h3⟩ := h2 rfl
  have := hF.size_le
  have hlt := (total κ' (P l x Z)).resolve_right fun h => no_desc hF hL h _ .refl h3 (.inr rfl) (lt_P1' h2)
  have hlt := lt_le hlt (le_le (le_P2 (Z_le y)) hq)
  exact I_good n (by omega) (hF.nf hN.1) hκ' (G_iff.1 h3 C κ' hF hκ' trivial) hlt (.inl hlt)

/-- `b` の添字 `l` の成分がすべて `P l b Z` 未満なら、`J l (b < ·) b` も成り立つ。 -/
theorem J_good (hN : isNF b) (h : H l Tt (· < P l b Z) Tt b) : J l (b < ·) b :=
  G_iff.2 fun C w hF hw _ =>
    (J_M hw).2 (I_good _ .refl (hF.nf hN) hw (G_iff.1 h C w hF hw trivial) trivial (.inr rfl))

/-- 添字がすべて `m` 未満なら、レベル `m` の条件は何も言わない。 -/
theorem triv : ∀ {x c} {S : T → T → Prop} {φ}, isNF x → x < P m Z Z → G m β c S φ x
| Z, _, _, _, _, _ => trivial
| P _ _ _, _, _, _, h, hx => ⟨(nn · (Nat.le_of_lt (idx_lt hx))), fun _ _ =>
  ⟨triv h.2.1 (trans h.2.2.1 hx), fun e => nn (idx_lt hx) (Nat.le_of_eq e.symm)⟩⟩

theorem lt_self {c} : ∀ {x}, isNF x → x < P a b c → x < P a b x
| Z, _, _ => trivial
| P _ _ _, h, h' => h'.imp id (.imp id (.imp id fun h' => ⟨h'.1, h.2.2.1⟩))

theorem I_P : I l β S (P l b Z) ↔ H l β S β b := ⟨fun h => ((h.2 .refl trivial).2 rfl).2, fun h =>
  ⟨(nn · .refl), fun _ _ => ⟨trivial, fun _ => ⟨trivial, h⟩⟩⟩⟩

theorem Node (hN : isNF (P a b Z)) (hX : isNF X) (hlt : X < b) (hT : ∀ γ, Tf (J a fun t => γ < t ∧ X < t) X b)
    (hl : ∀ m, a < m → ∀ S, Dn S → (∀ z, z < P m X Z → S z) → Tf (H m Tt S Tt) X b) : isNF (P a X Z) :=
  ⟨hX, trivial, trivial, fun m hm => I_P.1 (self (w := P m b Z) (fun S hS hz => Tr.c1 .top (nn · .refl)
    (fun _ => hl m hm S hS hz) _ .top) (le_P1 (.inl hlt)) (.inr rfl) (I_P.2 (hN.2.2.2.1 m hm))),
      J_low hX hlt hN.2.2.2.2 hT⟩

/-- 文脈の穴を標準形のまま小さくする。 -/
theorem NFcx (hC : Fw l L C p q) (hN : isNF (C u)) (hs : isNF s) (h : s < u) (hl : s < M l)
    (H : ∀ {C}, Cx l L C → L ≤ C (P l L Z) → ∀ β [DecidablePred β], Up β → (∀ t, β t → C s < t) →
      Tf (J l β) s u ∧ ∀ S, Dn S → Tr l β S S s u) : isNF (C s) := by
  induction hC with
  | nil => exact hs
  | @c1 a C _ _ _ ha hL hC ih =>
    refine Node hN (ih hN.1) (hC.at.mono h) (fun γ => ?_) fun m hm S hS _ =>
      Tr.cx hC .top hS (fun _ _ _ _ _ _ => triv hs (lt_le hl (ge_P (Nat.lt_of_le_of_lt ha hm)))) _ .top
    obtain h2 | rfl := Nat.lt_or_eq_of_le ha
    · exact TJ.cx hC (.and _ _) (fun _ _ _ _ => triv hs (lt_le hl (ge_P h2))) fun _ _ _ _ _ _ _ _ _ =>
        triv hs (lt_le hl (ge_P h2))
    · have ⟨h3, h4⟩ := H hC.at (hL rfl) (fun t => γ < t ∧ C s < t) (.and _ _) fun _ => And.right
      exact TJ.cx hC (.and _ _) h3 fun _ => h4
  | c2 _ hC ih => exact ⟨hN.1, ih hN.2.1, lt_self (ih hN.2.1) (trans (hC.at.mono h) hN.2.2.1), hN.2.2.2⟩

theorem Fw.size_cap (h : Fw l L C x κ) (X : T) : size (C X) ≤ size x + size X := by
  induction h with
  | nil => exact Nat.le_add_left _ _
  | c1 _ _ _ ih | c2 _ _ ih => simp only [size] at *; omega

theorem no_cap (hC : Cx l L C) (hh : Cx (l + 1) Z h) (hL : L = h (M l))
    (h1 : C (P l (h w) Z) < L) (h2 : L ≤ C (P l L Z)) : False := by
  have ⟨κ, h3, h4, h5, _⟩ := (hC _).btw (.inl h1) h2
  obtain ⟨e1, e2, rfl, h6, h7⟩ := btw1 h4 h5
  have ⟨ε, h8, _⟩ := (hh _).btw h6 (hL ▸ h7)
  have h9 := h8.size_cap (M l)
  cases h3 with
  | nil => exact absurd_le (.inl .refl : P l e1 e2 < M l) (hL ▸ (hh _).ge (.inr rfl))
  | c1 _ _ h | c2 _ h => have := h.size_le; simp only [size, ← hL] at this h9; omega

theorem hole {S : T → T → Prop} {φ' e} (hm : m < l) (hF : Fw l L C e κ) (hφ : Up φ)
    (h : ∀ Y, φ' Y → φ Y ∨ ∃ r, φ (C r)) (g : G m β c S φ e) (g' : G m β c S (fun t => φ' (C t)) s) :
    G m β c S φ' (C s) := by
  refine G_iff.2 fun D κ' hD hκ hc => if h0 : κ' = Z then h0 ▸ trivial else ?_
  obtain ⟨D', rfl, h1⟩ | ⟨h1, h2⟩ := split hF h0 (lt_le hκ (ge_P hm)) hD
  · exact G_iff.1 g' _ _ h1 hκ hc
  · exact G_iff.1 g _ _ h1 hκ ((h _ hc).elim id fun ⟨r, hr⟩ => hφ _ _ (.inl (h2 r _ hκ)) hr)

theorem NFom (hh : Cx (l + 1) Z h) (hL : L = h (M l)) (hg : Cx l L g) (hN : isNF (g (P l L Z)))
    (hw : w < M l) (hs : isNF (P l (h w) Z)) : isNF (g (P l (h w) Z)) := by
  refine NFcx (hg Z) hN hs (lt_P1 (hL ▸ hh.mono hw)) (.inl .refl) fun hC h1 β _ hβ h2 => ?_
  have key S : Tf (H l β S β) (h w) L := fun e h3 h4 k =>
    have ⟨κ, h5, _⟩ := (hh _).btw h3 (hL ▸ h4)
    hole .refl h5 hβ (fun _ => .inl) k ((G_M hw).2 fun h => (no_cap hC hh hL (h2 _ (hL ▸ h)) h1).elim)
  exact ⟨TJ.c1 (nn · .refl) fun _ S _ _ => key S, fun S hS => .c1 hS (nn · .refl) fun _ => key S⟩

theorem NFmah (hh : Cx (l + 1) Z h) (hN : isNF (h (M l))) (hs : isNF s) (h1 : s < M l) : isNF (h s) :=
  NFcx (hh Z) hN hs h1 (trans h1 (.inl .refl)) fun _ _ _ _ _ _ =>
    ⟨fun _ _ _ _ => triv hs h1, fun _ _ _ _ _ _ _ _ => triv hs h1⟩

theorem NFin (hh : Cx (l + 1) Z h) (hN : isNF (P l (h (M l)) Z)) (hs : isNF s) (h1 : s < M l)
    (hJ : ∀ β, (∀ t, β t → h s < t) → J l β s) : isNF (P l (h s) Z) :=
  Node hN (NFmah hh hN.1 hs h1) (hh.mono h1)
    (fun _ => TJ.cx (hh Z) (.and _ _) (fun _ _ _ _ => hJ _ fun _ => And.right) (nn · .refl))
    fun _ hm _ hS _ => Tr.cx (hh Z) .top hS (fun _ _ _ _ _ _ => triv hs (lt_le h1 (ge_P hm))) _ .top

end T

namespace T

/-- 基本列の項 `x'` と元の項 `x` の関係。 -/
structure R (x' x : T) : Prop where
  nf : isNF x'
  lt : x' < x
  tr : ∀ {m β S}, Up β → Dn S → Tr m β S S x' x
  tj : ∀ {m β} [DecidablePred β], Up β → Tf (J m β) x' x

variable {m l a : Nat} {β S c φ : T → Prop} {L b b0 w x κ X : T} {g h A E C K : T → T}

theorem R.c1 (nf : isNF (P a X Z)) (lt : X < b) (tr : ∀ {β S}, Up β → Dn S → Tf (H a β S β) X b)
    (tr' : ∀ {m β S}, m < a → Up β → Dn S → Tr m β S S X b)
    (tj : ∀ {m β} [DecidablePred β], m < a → Up β → Tf (J m β) X b) : R (P a X Z) (P a b Z) where
  nf := nf
  lt := lt_P1 lt
  tr hβ hS := .c1 hS (tr' · hβ hS) fun e => e ▸ tr hβ hS
  tj hβ := TJ.c1 (tj · hβ) fun e _ hS _ => e ▸ tr hβ hS

theorem R.c2 {c c'} (hN : isNF (P a b c)) (h : R c' c) : R (P a b c') (P a b c) where
  nf := ⟨hN.1, h.nf, lt_self h.nf (trans h.lt hN.2.2.1), hN.2.2.2⟩
  lt := lt_P2 h.lt
  tr hβ hS := .c2 hS (fun _ => h.tr hβ hS) fun _ => h.tr hβ hS
  tj hβ := TJ.c2 (fun _ => h.tj hβ) fun _ _ hS => h.tr hβ hS

theorem R.c0 (hN : isNF (P a b Z)) (h : R X b) : R (P a X Z) (P a b Z) :=
  .c1 (Node hN h.nf h.lt (fun _ => h.tj (.and _ _)) fun _ _ _ hS _ => h.tr .top hS _ .top) h.lt
    (fun hβ hS => h.tr hβ hS _ hβ) (fun _ => h.tr) fun _ => h.tj

theorem iter_ind {F : T → T} {p q : T → Prop} (h0 : p Z) (h : ∀ X, p X → p (F X) ∧ q (F X)) (t : T) : q
    (iter F t) := by
  have ⟨X, h1, h2⟩ : ∃ X, p X ∧ iter F t = F X := by
    induction t with
    | Z => exact ⟨Z, h0, rfl⟩
    | P _ _ t _ ih => have ⟨X, h1, h2⟩ := ih; exact ⟨F X, (h X h1).1, congrArg F h2⟩
  exact h2 ▸ (h X h1).2

/-- 反復の項 `X` が、レベル `m` の条件を `K` に沿う項 `e` から受け継ぐこと。 -/
def It (m : Nat) (K : T → T) (X : T) : Prop := ∀ (l) {L β c S φ φ' e κ}, m < l → Fw l L K e κ → Up φ →
  (∀ Y, φ' Y → φ Y ∨ ∃ r, φ (K r)) → G m β c S φ e → G m β c S φ' X

theorem It.z : It m K Z := by unfold It; intros; exact trivial

theorem It.s {j : T → T} (h : It m K w)
    (hj : ∀ {β c S φ}, G m β c S (fun t => φ (j t)) w → G m β c S φ (j w)) : It m K (K (j w)) :=
  fun l _ _ _ _ _ _ _ _ hm hF hφ hc g => hole hm hF hφ hc g
    (hj (h l hm hF hφ (fun _ h' => (hc _ h').elim (.inr ⟨_, ·⟩) .inr) g))

theorem It.tf {S : T → T → Prop} (h : It m K (K w)) (hK : Cx l L K) (hm : m < l) (hφ : Up φ) :
    Tf (G m β c S φ) (K w) (K (M l)) :=
  fun _ h1 h2 => have ⟨_, h4, _⟩ := (hK _).btw h1 h2; h l hm h4 hφ fun _ => .inl

theorem S3 (hN : isNF (P a (K (M l)) Z)) (ha : a < l) (hK : Cx l Z K)
    (hK' : ∀ X, isNF (P l X Z) → H l Tt (· < P l X Z) Tt X → isNF (K (P l X Z))) :
    ∀ t, R (P a (iter (fun x => K (P l x Z)) t) Z) (P a (K (M l)) Z) := by
  refine iter_ind (p := fun X => isNF (P a X Z) ∧ X < K (M l) ∧ X < K (P l X Z) ∧ ∀ m, m < l → It m K X)
    (q := fun X => R (P a X Z) (P a _ Z)) ?_ fun X ⟨h1, h2, h3, h4⟩ => ?_
  · have h {t} (h : P l Z Z ≤ t) : Z < K t := lt_le (t := P l Z Z) trivial ((hK _).ge h)
    exact ⟨⟨trivial, trivial, trivial, fun _ _ => trivial, trivial⟩, h (ge_P (Nat.le_succ l)), h (.inr rfl),
      fun _ _ => .z⟩
  · have hX' := h1.2.2.2.1 l ha
    have hs : isNF (P l X Z) := ⟨h1.1, trivial, trivial, fun m hm => h1.2.2.2.1 m (Nat.lt_trans ha hm),
      J_good h1.1 hX'⟩
    have hX := hK.mono (x' := P l X Z) (x := M l) (.inl .refl)
    have hI m hm : It m K (K (P l X Z)) := (h4 m hm).s (j := (P l · Z)) fun h => ⟨fun _ => ⟨h, trivial⟩, (nn hm ·)⟩
    have hN' := Node hN (hK' X hs hX') hX (fun _ => (hI a ha).tf hK ha .top) fun m _ S hS hz =>
      if hm : m < l then (hI m hm).tf hK hm .top else
      Tr.cx (hK Z) .top hS (x' := P l X Z) (x := M l) (fun φ _ _ _ _ _ =>
        ⟨(absurd · hm), fun _ _ => ⟨trivial, fun e =>
        have h3 : P l X Z < P m (K (P l X Z)) Z := e ▸ lt_P1 h3
        ⟨hz _ h3, e ▸ mono_S (fun z h => hz z (trans h h3)) (fun _ z h => hz z (trans h h3)) hX'⟩⟩⟩) _ .top
    exact ⟨⟨hN', hX, hK.mono (lt_P1 h3), hI⟩, .c1 hN' hX (fun hβ _ => (hI a ha).tf hK ha hβ)
      (fun hm _ _ _ => (hI _ (Nat.lt_trans hm ha)).tf hK (Nat.lt_trans hm ha))
      fun hm _ => (hI _ (Nat.lt_trans hm ha)).tf hK (Nat.lt_trans hm ha) .top⟩

theorem RB (hh : Cx (l + 1) Z h) (hA : Cx (l + 1) Z A) (hN : isNF (P l (h (M l)) Z))
    (hX : isNF (P l (A w) Z)) (hlt : A w < h (M l)) (hw : w < M l) (hZ : P l Z Z ≤ w) : isNF (P l (h w) Z) := by
  have hw' := (hA w).nf hX.1
  refine NFin hh hN hw' hw fun β hβ => (J_M hw).2 (mono_β hβ (I_low _ (Γ := (· = A w)) .refl hw' hw ⟨⟨_, rfl⟩, ?_⟩
    fun γ e => (J_M hw).1 (mono_β (fun _ h => e ▸ h.1) (G_iff.1 hX.2.2.2.2 _ _ (hA w) hw trivial))))
  rintro u C κ _ _ _ hF _ _ hc rfl h2 k
  have h2 := le_lt h2 hlt
  have ⟨κ', h3, h4, _, h5⟩ := (hh w).btw (.inl hc) (.inl h2)
  obtain ⟨x, y, rfl⟩ := idx_eq (le_le hZ h4) (h5 h2)
  exact absurd_le ((G_iff.1 k _ _ (hF.cap (κ' := P l x y) nofun (h5 h2) h3) (h5 h2) ⟨hlt, hh.mono hw⟩).2 .refl
    trivial |>.2 rfl).1 h4

theorem Cx.in (hC : Cx l L C) (hh : Cx (l + 1) Z h) : Cx l Z fun t => C (P l (h t) Z) := fun X =>
  (hC _).join (E := fun t => P l (h t) Z) .refl (.c1 .refl (fun _ =>
    Z_le _) ((hh X).join (E := id) (Nat.le_succ l) .nil))

theorem S4 (hh : Cx (l + 1) Z h) (hA : Cx (l + 1) Z A) (hE : Cx l (h (M l)) E) (hg : Cx l (h (M l)) fun t => A (E t))
    (hM : ∀ Y, E (P l Y Z) < M l) (hN : isNF (P l (A (E (P l (h (M l)) Z))) Z)) (hlt : A (E (P l (h (M l)) Z)) < h
      (M l)) :
    ∀ t, R (P l (A (iter (fun w => E (P l (h w) Z)) t)) Z) (P l (A (E (P l (h (M l)) Z))) Z) := by
  let F w := E (P l (h w) Z)
  have hF : Cx l Z F := hE.in hh
  have hNL : isNF (P l (h (M l)) Z) := (hg _).nf hN.1
  have hZ w : P l Z Z ≤ F w := (hE _).ge (ge_P .refl)
  refine iter_ind (p := fun w => isNF (P l (h w) Z) ∧ w < M l ∧ w < F w ∧ (∀ m, m < l → It m F w) ∧
      ∀ β, Up β → ∀ S, Dn S → (∀ z, z < w → S z) → Tf (I l β S) w (F (M l)))
    (q := fun X => R (P l (A X) Z) (P l _ Z)) ?_ fun w ⟨h1, hw, h3, h4, h5⟩ => ?_
  · exact ⟨NFin hh hNL (s := Z) trivial trivial fun _ _ => trivial, trivial, lt_le (t := P l Z Z) trivial (hZ Z),
      fun _ _ => .z, fun _ _ _ _ _ _ _ _ _ => trivial⟩
  have hb := hg.mono (lt_P1 (a := l) (c := Z) (c' := Z) (hh.mono hw))
  have hw' := hM (h w)
  have hI m hm : It m F (F w) := (h4 m hm).s (j := id) id
  have hT {β S} (hβ : Up β) (hS : Dn S) (hz : ∀ z, z < F w → S z) : ∀ {k}, Dn k → Tr l β S k (F w) (F (M l)) :=
    fun hk φ _ e h1 h2 g => (G_M hw').2 fun hφ => by
      have he := le_lt h2 (hM _)
      have g := (G_M he).1 g hφ
      have h5 := h5 β hβ S hS (fun z h => hz z (trans h h3)) e (le_le (.inl h3) h1) h2 (G_c he trivial g)
      have ht : Tr l β S S w (M l) := fun _ _ _ _ _ _ => (G_M hw).2 fun _ => G_c hw (hz _ h3) h5
      have ht {k} (hk : Dn k) : Tr l β S k (P l (h w) Z) (P l (h (M l)) Z) :=
        .c1 hk (nn · .refl) fun _ => Tr.cx (hh Z) hβ hS ht _ hβ
      exact Tr.cxk (hE Z) hβ hS (ht hS) hk (ht hk) _ .top e h1 h2 g
  have hTr {β S} (hβ : Up β) (hS : Dn S) : Tr l β S S (F w) (F (M l)) := fun φ hφ e h1 h2 g =>
    (G_M hw').2 fun hM' => by
    have he := le_lt h2 (hM _)
    obtain ⟨x, y, rfl⟩ := idx_eq (le_le (hZ w) h1) he
    have hS' := hS _ _ h1 (((G_M he).1 g hM').2 .refl trivial |>.2 rfl).1
    exact (G_M hw').1 (hT hβ hS (fun z h => hS _ _ (.inl h) hS') hS φ hφ _ h1 h2 g) hM'
  have hNX := Node hN (NFom hh rfl hg hN.1 hw h1) hb (fun γ => TJ.cx (hA Z) (.and _ _) (fun e h1 h2 g => (J_M hw').2
      (self (fun _ hS hz => hT (.and _ _) hS hz .top _ .top) h1 h2 ((J_M (le_lt h2 (hM _))).1 g))) (nn · .refl))
    fun m hm S hS _ => Tr.cx (hg Z) .top hS (fun _ _ _ _ _ _ => triv h1 (.inl hm)) _ .top
  exact ⟨⟨RB hh hA hNL hNX (trans hb hlt) hw' (hZ w), hw', hF.mono h3, hI, fun β hβ S hS hz =>
    hT hβ hS hz .top _ .top⟩,
    .c1 hNX hb (fun hβ hS => Tr.cx (hA Z) hβ hS (hTr hβ hS) _ hβ)
      (fun hm hβ hS => Tr.cx (hA Z) hβ hS fun _ => (hI _ hm).tf hF hm)
      fun hm hβ => TJ.cx (hA Z) hβ ((hI _ hm).tf hF hm .top) fun h => nn hm (Nat.le_of_succ_le h)⟩

theorem S2 (hN : isNF (P a b Z)) (h : R b0 b) : ∀ t, R (iter (P a b0) t) (P a b Z) := by
  have h0 := (R.c0 hN h).nf
  refine iter_ind (q := (R · (P a b Z))) (p := fun y => isNF y ∧ y < P a b0 y ∧
    (∀ {m β c} {S : T → T → Prop} {φ φ'}, m < a → G m β c S (fun t => φ (P a t Z)) b0 → Up φ →
      (∀ Y, φ' Y → φ Y ∨ ∃ r, φ (P a b0 r)) → G m β c S φ' y) ∧
    ∀ {m β S}, Dn S → a ≤ m → (a = m → S y ∧ H m β S β b0) → H m β S Tt y)
    ⟨trivial, trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩ fun y ⟨h1, h2, h3, h4⟩ => ?_
  have hy : P a b0 Z ≤ P a b0 y := le_P2 (Z_le y)
  have h1' : isNF (P a b0 y) := ⟨h0.1, h1, h2, h0.2.2.2⟩
  have h3' {m β c} {S : T → T → Prop} {φ φ' : T → Prop} (hm : m < a) (g : G m β c S (fun t => φ (P a t Z)) b0)
      (hφ : Up φ) (hc : ∀ Y, φ' Y → φ Y ∨ ∃ r, φ (P a b0 r)) : G m β c S φ' (P a b0 y) :=
    ⟨fun _ => ⟨G_mono (fun _ => id) (fun _ _ => id) (fun _ => id) (fun t ht h' => (hc _ h').elim id fun ⟨r, hr⟩ =>
      hφ _ _ (.inl (lt_P1 ht)) hr) g, h3 hm g hφ fun Y h' => (hc _ h').elim (.inr ⟨_, ·⟩) .inr⟩, (nn hm ·)⟩
  have h4' {m β S} (hS : Dn S) (hi : a ≤ m) (hb : a = m → S (P a b0 y) ∧ H m β S β b0) : H m β S Tt (P a b0 y) :=
    ⟨(nn · hi), fun _ _ => ⟨h4 hS hi fun e => ⟨hS _ _ (.inl h2) (hb e).1, (hb e).2⟩, hb⟩⟩
  refine ⟨⟨h1', lt_P2 h2, h3', h4'⟩, h1', lt_P1 h.lt, fun {m _ S} hβ hS φ hφ e h5 h6 g => ?_,
    fun {m _} _ hβ e h5 h6 g => ?_⟩
  <;> obtain ⟨e1, e2, rfl, h7, h8⟩ := btw1 (le_le hy h5) h6 <;> obtain hm | hm := Nat.lt_or_ge m a
  · exact h3' hm (h.tr hβ hS _ hφ.P1 e1 h7 h8 (g.1 hm).1) hφ fun _ => .inl
  · refine (G_M (P_M.2 hm)).2 fun hM => h4' hS hm fun i => ?_
    have g := (g.2 hm hM).2 i
    exact ⟨hS _ _ h5 g.1, h.tr hβ hS _ hβ e1 h7 h8 g.2⟩
  · exact h3' hm (h.tj hβ e1 h7 h8 (g.1 hm).1) .top fun _ => .inl
  · refine (J_M (P_M.2 hm)).2 (self (w := P a b Z) (fun S hS hz e h5 h6 g => ?_) h5 h6 ((J_M (P_M.2 hm)).1 g))
    obtain ⟨e1, e2, rfl, h7, h8⟩ := btw1 (le_le hy h5) h6
    have hb i := h.tr hβ hS _ hβ e1 h7 h8 ((g.2 hm trivial).2 i).2
    exact ⟨(nn · hm), fun _ _ => ⟨h4 hS hm fun i => ⟨hz _ h2, hb i⟩, fun i => ⟨trivial, hb i⟩⟩⟩

end T

namespace T

variable {m l a : Nat} {β S φ : T → Prop} {L b b0 c x y κ X : T} {C g h k A E K f : T → T}

/-- `x < C X` を文脈 `C` に沿って下りる。 -/
theorem down {l'} (hC : Cx l' L C) (hl : l ≤ l') (hβ : Up β) (hL : l' = l → β L) (hX : X ≤ M l) (h0 : Z < X)
    (hφ : Up φ) (hM : φ (C (M l))) (g : H l β S φ x) (h : x < C X) :
    ∃ κ, κ < X ∧ H l β S Tt κ ∧ size κ ≤ size x ∧ ∀ w, κ < w → x < C w := by
  obtain h1 | h1 := total x (C Z)
  · exact ⟨Z, h0, trivial, Nat.zero_le _, fun w hw => trans h1 (hC.mono hw)⟩
  · have ⟨κ, h2, _, _, h3⟩ := (hC _).btw h1 (.inl h)
    exact ⟨κ, h3 h, h2.path hl hβ hL (lt_le (h3 h) hX) hφ hM g, h2.size_le, fun _ => h2.lt⟩

theorem cof3 (hK : Cx l Z K) (hS : ∀ z, S z → z < P l (K (M l)) Z) : ∀ n {k}, size k < n → k < K (M l) →
    H l Tt S Tt k → ∃ t, k < iter (fun x => K (P l x Z)) t
| 0, _, h, _, _ => nomatch h
| n + 1, k, hs, h, hG => by
  have ⟨κ, h1, h2, h3, h4⟩ := down hK .refl .top (fun _ => trivial) (.inr rfl) trivial .top trivial hG h
  cases κ with
  | Z => exact ⟨Z, h4 _ trivial⟩
  | P i κ1 κ2 =>
    obtain h5 | h5 := Nat.lt_or_eq_of_le (P_M.1 h1)
    · exact ⟨Z, h4 _ (.inl h5)⟩
    subst i
    have ⟨h5, h6⟩ := (h2.2 .refl trivial).2 rfl
    have ⟨t, ht⟩ := cof3 hK hS n (by simp only [size] at h3; omega) (lt_P1' (hS _ h5)) h6
    exact ⟨P 0 Z t, h4 _ (lt_P1 ht)⟩

theorem cof4 (hh : Cx (l + 1) Z h) (hE : Cx l (h (M l)) E) (hβ : Up β) (hL : β (h (M l)))
    (hS : ∀ z, S z → z < E (P l (h (M l)) Z)) : ∀ n {k}, size k < n → k < E (P l (h (M l)) Z) →
    H l β S Tt k → ∃ t, k < iter (fun w => E (P l (h w) Z)) t
| 0, _, h, _, _ => nomatch h
| n + 1, k, hs, hk, hG => by
  have hM : P l (h (M l)) Z < M l := .inl .refl
  have ⟨κ, h1, h2, h3, h4⟩ := down hE .refl hβ (fun _ => hL) (.inl hM) trivial .top trivial hG hk
  cases κ with
  | Z => exact ⟨Z, h4 _ trivial⟩
  | P i κ1 κ2 =>
    obtain h5 | h5 := Nat.lt_or_eq_of_le (P_M.1 (trans h1 hM))
    · exact ⟨Z, h4 _ (.inl h5)⟩
    subst i
    have ⟨κ', h7, h8, h9, h0⟩ := down hh (Nat.le_succ l) hβ (absurd · (Nat.succ_ne_self l)) (.inr rfl) trivial hβ hL
      ((h2.2 .refl trivial).2 rfl).2 (lt_P1' h1)
    suffices ∃ t, κ' < iter (fun w => E (P l (h w) Z)) t from this.elim fun t ht => ⟨P 0 Z t, h4 _ (lt_P1 (h0 _ ht))⟩
    have hZ : P l Z Z ≤ iter (fun w => E (P l (h w) Z)) Z := (hE _).ge (ge_P .refl)
    cases κ' with
    | Z => exact ⟨Z, lt_le (t := P l Z Z) trivial hZ⟩
    | P i x y =>
      obtain h | h := Nat.lt_or_eq_of_le (P_M.1 h7)
      · exact ⟨Z, lt_le (t := P l Z Z) (.inl h) hZ⟩
      · exact cof4 hh hE hβ hL hS n (by simp only [size] at *; omega)
          (hS _ ((h8.2 (Nat.le_of_eq h) trivial).2 h).1) h8

theorem cof1 (h : ∀ y1 y2, isNF (P a y1 y2) → y1 < b → ∃ t, y1 < f t) : ∀ y, isNF y → y < P a b Z → ∃ t,
    y < P a (f t) Z
| Z, _, _ => ⟨Z, trivial⟩
| P i y1 y2, hy, hl => by
  obtain h1 | ⟨rfl, h1⟩ := lt_P.1 hl
  · exact ⟨Z, .inl h1⟩
  · exact (h y1 y2 hy (lt_P1' hl)).imp fun _ => lt_P1

theorem cof2 (h : ∀ y, isNF y → y < b → y ≤ b0) : ∀ y, isNF y → y < P a b Z → ∃ t, y < iter (P a b0) t
| Z, _, _ => ⟨Z, trivial⟩
| P i y1 y2, hy, hl => by
  obtain h1 | ⟨h0, -⟩ := lt_P.1 hl
  · exact ⟨Z, .inl h1⟩
  subst i
  obtain h1 | h1 := h _ hy.1 (lt_P1' hl)
  · exact ⟨Z, lt_P1 h1⟩
  · subst y1
    have ⟨t, ht⟩ := cof2 h _ hy.2.1 (trans hy.2.2.1 hl)
    exact ⟨P 0 Z t, lt_P2 ht⟩

theorem lt_c2 : ∀ {y}, y < P a b c → (∀ c', y < P a b c') ∨ ∃ y2, y = P a b y2 ∧ y2 < c
| Z, _ => .inl fun _ => trivial
| P i y1 y2, h => by
  obtain h | ⟨rfl, h | ⟨rfl, h⟩⟩ := h
  · exact .inl fun _ => .inl h
  · exact .inl fun _ => lt_P1 h
  · exact .inr ⟨_, rfl, h⟩

/-- `df x` の意味。`one`・`om` では、項が標準形で `x` に追いつく。`Mah`・`Om` では、関数が文脈になる。 -/
def Good (x : T) : D → Prop
| .zero => x = Z
| .one x0 => R x0 x ∧ ∀ y, isNF y → y < x → y ≤ x0
| .om f => (∀ t, R (f t) x) ∧ ∀ y, isNF y → y < x → ∃ t, y < f t
| .Mah l f => Cx (l + 1) Z f ∧ x = f (M l)
| .Om l L h A E => (Cx l L fun t => A (E t)) ∧ Cx (l + 1) Z A ∧ Cx l L E ∧ (∀ Y, E (P l Y Z) < M l) ∧
    x = A (E (P l L Z)) ∧ Cx (l + 1) Z h ∧ L = h (M l)

theorem Good.map (hx : Good x (.Om l L h A E)) (hM : ∀ t, g t < M a) (h1 : Cx l L fun t => g (A (E t)))
    (h2 : a ≠ l → Cx (l + 1) Z fun t => g (A t)) : Good (g x) ((D.Om l L h A E).map a g) := by
  obtain ⟨_, _, h3, h4, rfl, h5⟩ := hx
  by_cases h0 : a = l
  · subst a
    simp only [D.map, ite_true]
    exact ⟨h1, fun _ => .nil, h1, fun _ => hM _, rfl, h5⟩
  · simp only [D.map, h0, ite_false]
    exact ⟨h1, h2 h0, h3, h4, rfl, h5⟩

theorem good : ∀ {x}, isNF x → Good x (df x)
| Z, _ => rfl
| P a b Z, hN => by
  have h3 {l K} (hK : Cx l Z K) (hb : b = K (M l)) (hal : a < l)
      (hK' : ∀ X, isNF (P l X Z) → H l Tt (· < P l X Z) Tt X → isNF (K (P l X Z))) :
      Good (P a b Z) (.om fun t => P a (iter (fun x => K (P l x Z)) t) Z) := by
    subst hb
    exact ⟨S3 hN hal hK hK', cof1 fun y1 y2 hy h => cof3 hK (fun _ h' => trans h' (lt_P1 h)) _ .refl h
      (hy.2.2.2.1 l hal)⟩
  have ih := good hN.1
  unfold df
  revert ih
  cases df b with
  | zero =>
    rintro rfl
    cases a with
    | zero =>
      refine ⟨⟨trivial, trivial, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩, fun y _ h => ?_⟩
      cases y with
      | Z => exact .inr rfl
      | P => exact nomatch idx_lt h
    | succ l => exact ⟨fun _ => .nil, rfl⟩
  | one x0 => exact fun ih => ⟨S2 hN ih.1, cof2 ih.2⟩
  | om f => exact fun ih => ⟨fun t => .c0 hN (ih.1 t), cof1 fun _ _ hy => ih.2 _ hy.1⟩
  | Mah l f =>
    rintro ⟨hf, rfl⟩
    dsimp only
    split
    · exact h3 (fun X => (hf X).join (E := id) (Nat.le_succ l) .nil) rfl ‹_› fun X hs _ =>
        NFmah hf hN.1 hs (.inl .refl)
    split
    · subst a; exact ⟨fun _ => .nil, fun _ => .nil, fun _ => .nil, fun _ => .inl .refl, rfl, hf, rfl⟩
    · exact ⟨fun X => .c1 (by omega) (fun _ => Z_le _) (hf X), rfl⟩
  | Om l L h A E =>
    intro hx
    have ⟨hg, hA, hE, hM, h1, hh, h2⟩ := hx
    dsimp only
    split
    · subst h1 h2
      exact h3 (hg.in hh) rfl ‹_› fun X hs hJ => have hM := .inl .refl
        NFom hh rfl hg hN.1 hM (NFin hh ((hg _).nf hN.1) hs hM fun β _ =>
          ⟨(nn · .refl), fun _ _ =>
            ⟨trivial, fun _ => ⟨trivial, G_mono (fun _ => id) (fun _ _ => id) (fun _ _ => trivial) (fun _ _ _ =>
              trivial) hJ⟩⟩⟩)
    split
    · obtain ⟨rfl, hlt⟩ := ‹_›
      subst h1 h2
      refine ⟨S4 hh hA hE hg hM hN hlt, cof1 fun y1 y2 hy h2 => ?_⟩
      obtain h3 | h3 := total y1 (A Z)
      · exact ⟨Z, trans h3 (hA.mono (lt_le (t := P a Z Z) trivial ((hE _).ge (ge_P .refl))))⟩
      have ⟨κ, h4, _, _, h6⟩ := (hA _).btw h3 (.inl h2)
      have h6 := h6 h2
      exact (cof4 (S := (· ≤ κ)) hh hE (fun _ _ h h' => lt_le h' h) (trans h2 hlt) (fun _ h => le_lt h h6) _ .refl h6
        (J_leaf hy.2.2.2.2 h4 (trans h6 (hM _)))).imp fun _ => h4.lt
    · have h0 : l ≤ a := Nat.le_of_not_lt ‹_›
      have hL e := (total _ _).resolve_left (‹¬ (_ ∧ _)› ⟨e, ·⟩)
      exact hx.map (g := (P a · Z)) (fun _ => .inl .refl) (fun X => .c1 h0 (h1 ▸ hL) (hg X))
        fun h X => .c1 (Nat.lt_of_le_of_ne h0 (Ne.symm h)) (fun _ => Z_le _) (hA X)
| P a b (P i x y), hN => by
  have hl {l κ} {f : T → T} {L} (h : Cx l L f) (e : P i x y = f κ) (hκ : P l Z Z ≤ κ) : l ≤ a := by
    have h1 : l ≤ i := (le_P.1 (e ▸ (h _).ge hκ)).elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
    exact Nat.le_trans h1 (hN.2.2.1.elim Nat.le_of_lt fun h => Nat.le_of_eq h.1)
  have ih := good hN.2.1
  unfold df
  revert ih
  cases df (P i x y) with
  | zero => exact nofun
  | one f => exact fun ih => ⟨.c2 hN ih.1, fun y hy h => (lt_c2 h).elim (.inl <| · _) fun ⟨_, e, h'⟩ => by
      subst e; exact le_P2 (ih.2 _ hy.2.1 h')⟩
  | om f => exact fun ih => ⟨fun t => .c2 hN (ih.1 t), fun y hy h => (lt_c2 h).elim (⟨Z, · _⟩) fun ⟨_, e, h'⟩ => by
      subst e; exact (ih.2 _ hy.2.1 h').imp fun _ => lt_P2⟩
  | Mah l f => exact fun ⟨hf, hb⟩ => ⟨fun X => .c2 (hl hf hb (.inr rfl)) (hf X), congrArg (P a b) hb⟩
  | Om l L h A E =>
    intro hx
    have h0 := hl hx.1 hx.2.2.2.2.1 (ge_P .refl)
    exact hx.map (g := P a b) (fun _ => .inl .refl) (fun X => .c2 h0 (hx.1 X))
      fun h X => .c2 (Nat.lt_of_le_of_ne h0 (Ne.symm h)) (hx.2.1 X)

end T

/-! ## 5. 結論 -/

def fund (s t : T) : T :=
  match df s with
  | .zero => Z
  | .one x => x
  | .om f | .Mah _ f => f t
  | .Om _ _ _ A E => A (E t)

/-- `t` が `dom s` に入ること。 -/
def Dm (s t : T) : Prop :=
  match df s with
  | .zero => False
  | .one _ | .om _ => True
  | .Mah l _ => t < M l
  | .Om l L _ _ _ => t < P l L Z

inductive isOT : T → Prop where
| base (n : Nat) : isOT (P 0 (P 0 (P n Z Z) Z) Z)
| step (s t : T) (h : isOT s) : isOT (fund s t)

inductive isSubT : T → T → Prop where
| refl (x : T) : isSubT x x
| arg {x a b c} (h : isSubT x b) : isSubT x (P a b c)
| tail {x a b c} (h : isSubT x c) : isSubT x (P a b c)

def isSubOT (s : T) : Prop := ∃ y, isOT y ∧ isSubT s y

namespace T

variable {x y s t : T} {l : Nat}

theorem Fw.big {L C p q} (hC : Fw l L C p q) (hL : M l ≤ L) (hN : isNF (C (P l L Z))) : ¬ C (P l L Z) < P 0 (M 0)
    Z := by
  have h0 {a b c} (h : P a b c < P 0 (M 0) Z) : a = 0 := (h.resolve_left (Nat.not_lt_zero _)).1
  induction hC with intro h <;> cases h0 h
  | nil => exact absurd_le (lt_P1' h) hL
  | c1 ha hLa =>
    cases Nat.le_zero.1 ha
    exact absurd_le (lt_P1' h) (le_le hL (hLa rfl))
  | c2 _ _ ih => exact ih hN.2.1 (trans hN.2.2.1 h)

/-- 基本列の項はもとの項より小さい。可算な標準形の `dom` は `Mah`・`Om` にならず、項は標準形で、もとの項に追いつく。 -/
theorem fund_spec (hs : isNF s) : (∀ t, Dm s t → fund s t < s) ∧ (s < P 0 (M 0) Z →
    (∀ t, isNF (fund s t) ∧ fund s t ≤ s) ∧ ∀ x, isNF x → x < s → ∃ t, Dm s t ∧ x ≤ fund s t) := by
  have hg := good hs
  unfold fund Dm
  revert hg
  cases df s with
  | zero => rintro rfl; exact ⟨fun _ => False.elim, fun _ => ⟨fun _ => ⟨trivial, .inr rfl⟩, fun _ _ h =>
      (not_lt_Z _ h).elim⟩⟩
  | one => exact fun hg => ⟨fun _ _ => hg.1.lt, fun _ => ⟨fun _ => ⟨hg.1.nf, .inl hg.1.lt⟩, fun x hx h =>
      ⟨Z, trivial, hg.2 x hx h⟩⟩⟩
  | om => exact fun hg => ⟨fun t _ => (hg.1 t).lt, fun _ => ⟨fun t => ⟨(hg.1 t).nf, .inl (hg.1 t).lt⟩, fun x hx h =>
      (hg.2 x hx h).imp fun _ h => ⟨trivial, .inl h⟩⟩⟩
  | Mah l => exact fun ⟨hf, e⟩ => ⟨fun _ h => e ▸ hf.mono h, fun h => absurd_le h (e ▸ le_le (t := M l)
      (.inl (.inl l.succ_pos)) ((hf _).ge (.inr rfl)))⟩
  | Om =>
    rintro ⟨hg, _, _, _, rfl, hh, rfl⟩
    exact ⟨fun _ h => hg.mono h, fun h => ((hg Z).big ((hh _).ge (.inr rfl)) hs h).elim⟩

theorem G_all {m n β c} {S : T → T → Prop} (hc : m < n → ∀ u v, u < P n Z Z → c (P m u v))
    (hS : m < n → ∀ w u v, u < P n Z Z → S w (P m u v)) : ∀ {x φ}, top x ≤ n → G m β c S φ x
| Z, _, _ => trivial
| P i u v, _, h => by
  simp only [top, Nat.max_le] at h
  exact ⟨fun _ => ⟨G_all hc hS h.2.1, G_all hc hS h.2.2⟩, fun _ _ => ⟨G_all (hS · _) (fun h _ => hS h _) h.2.2,
    fun e =>
    ⟨e ▸ hc (e ▸ h.1) u v (top_lt h.2.1), G_all (hS · _) (fun h _ => hS h _) h.2.1⟩⟩⟩

theorem pad {n} (hx : isNF x) (h : top x ≤ n) : isNF (P 0 (P 0 (P n Z x) Z) Z) := by
  have hB : isNF (P n Z x) := ⟨trivial, hx, lt_le (top_lt h) (le_P2 (Z_le _)), fun _ _ => trivial, trivial⟩
  have hS {m} : ∀ u v, u < P n Z Z → P m u v < P m (P n Z x) Z := fun _ _ h => lt_P1 (lt_le h (le_P2 (Z_le _)))
  have hH {m β φ} : H m β (· < P m (P n Z x) Z) φ (P n Z x) :=
    ⟨fun _ => ⟨trivial, G_all (fun _ => hS) (fun _ _ => hS) h⟩, fun _ _ => ⟨G_all (fun _ => hS) (fun _ _ => hS) h,
      fun e => ⟨e ▸ lt_P1 trivial, trivial⟩⟩⟩
  have hA : isNF (P 0 (P n Z x) Z) := ⟨hB, trivial, trivial, fun _ _ => hH, J_good hB hH⟩
  exact ⟨hA, trivial, trivial, fun _ hl => triv hA (.inl hl),
    (J_M (P_M.2 .refl)).2 (I_P.2 hH)⟩

theorem isOT.nf (h : isOT s) : isNF s ∧ s < P 0 (M 0) Z := by
  induction h with
  | base n => exact ⟨pad trivial (Nat.zero_le n), .inr ⟨rfl, .inl (.inl Nat.zero_lt_one)⟩⟩
  | step s t _ ih =>
    have h := ((fund_spec ih.1).2 ih.2).1 t
    exact ⟨h.1, le_lt h.2 ih.2⟩

end T

open T

theorem fund_cofinal (s x : T) (hs : isOT s) (hx : isOT x) (h : x < s) : ∃ t, Dm s t ∧ x ≤ fund s t :=
  ((fund_spec hs.nf.1).2 hs.nf.2).2 x hx.nf.1 h

theorem isOT_iff (x : T) : isOT x ↔ isNF x ∧ x < P 0 (P 1 Z Z) Z := by
  refine ⟨isOT.nf, fun ⟨hx, h⟩ => ?_⟩
  have H i s (a : At (fun _ => isNF) i s) : isOT s → x ≤ s → isOT x := by
    induction a with
    | @intro i s _ ih =>
      intro hs h
      obtain h | rfl := h
      · have ⟨h1, h2⟩ := fund_spec hs.nf.1
        have ⟨t, ht, h3⟩ := (h2 hs.nf.2).2 x hx h
        have hs := hs.step _ t
        exact ih i _ (.refl i) hs.nf.1 (h1 t ht) hs h3
      · exact hs
  suffices ∃ n, x ≤ P 0 (P 0 (P n Z Z) Z) Z from this.elim fun n h => H _ _ (nf_wf _) (.base n) h
  match x, h with
  | Z, _ => exact ⟨0, Z_le _⟩
  | P a b c, h =>
    cases (h.resolve_left (Nat.not_lt_zero _)).1
    exact ⟨top b, .inl (lt_P1 (match b, lt_P1' h with
      | Z, _ => trivial
      | P _ _ _, h => Nat.le_zero.1 (P_M.1 h) ▸ lt_P1
          (top_lt (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)))))⟩

theorem isSubT.nf : ∀ {x y}, isSubT x y → isNF y → isNF x
| _, _, .refl _, h => h
| _, _, .arg k, h => k.nf h.1
| _, _, .tail k, h => k.nf h.2.1

theorem isNF_iff_isSubOT (x : T) : isNF x ↔ isSubOT x := by
  constructor
  · exact fun h => ⟨_, (isOT_iff _).2 ⟨pad h .refl,
      .inr ⟨rfl, .inl (.inl Nat.zero_lt_one)⟩⟩, .arg (.arg (.tail (.refl x)))⟩
  · exact fun ⟨y, hy, h⟩ => h.nf hy.nf.1

def SubOT := {s : T // isSubOT s}

namespace SubOT

instance : LT SubOT := ⟨fun x y => x.1 < y.1⟩

theorem wellFounded : WellFounded fun a b : SubOT => a < b := by
  suffices H : ∀ i x, At (fun _ => isNF) i x → ∀ h, Acc (fun a b : SubOT => a < b) ⟨x, h⟩ from
    ⟨fun a => H _ _ (nf_wf a.1) a.2⟩
  intro i x a
  induction a with
  | intro _ ih => exact fun h => .intro _ fun y hy => ih _ _ (.refl _) ((isNF_iff_isSubOT _).2 y.2) hy _

instance : WellFoundedRelation SubOT := ⟨(· < ·), wellFounded⟩

def fundStep (x y : SubOT) : Prop := ∃ t, Dm y.1 t ∧ x.1 = fund y.1 t

theorem fundStep_wellFounded : WellFounded fundStep := Subrelation.wf
  (fun {x y} ⟨_, h, e⟩ => show x.1 < y.1 from e ▸ (fund_spec ((isNF_iff_isSubOT _).2 y.2)).1 _ h) wellFounded

end SubOT

instance decNF : ∀ x, Decidable (isNF x)
| Z => .isTrue trivial
| P a b c =>
  have := decNF b; have := decNF c
  decidable_of_iff (isNF b ∧ isNF c ∧ c < P a b c ∧ (∀ l, l < top b → a < l → H l Tt (· < P l b Z) Tt b) ∧
    J a (b < ·) b) (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_left' ⟨fun h l hl =>
      (Nat.lt_or_ge l (top b)).elim (h l · hl) fun h => G_all (fun h' => nn h' h) (fun h' => nn h' h) .refl,
      fun h l _ => h l⟩))))

instance (x : T) : Decidable (isSubOT x) := decidable_of_iff _ (isNF_iff_isSubOT x)
instance (x : T) : Decidable (isOT x) := decidable_of_iff _ (isOT_iff x).symm

/-- 基本列を計算しない、標準形の有限の判定。 -/
def isNF.check (x : T) : Bool := decide (isNF x)

theorem isNF.check_iff_isSubOT (x : T) : isNF.check x = true ↔ isSubOT x :=
  decide_eq_true_iff.trans (isNF_iff_isSubOT x)

example : isSubOT (P 1 Z Z) ∧ ¬ isOT (P 1 Z Z) := by decide
example : isNF (P 1 (P 2 Z Z) Z) ∧ ¬ isNF (P 0 (P 1 (P 2 Z Z) Z) Z) := by decide

#print axioms fund_cofinal
#print axioms SubOT.wellFounded
#print axioms SubOT.fundStep_wellFounded
#print axioms isNF_iff_isSubOT
#print axioms isNF.check_iff_isSubOT
