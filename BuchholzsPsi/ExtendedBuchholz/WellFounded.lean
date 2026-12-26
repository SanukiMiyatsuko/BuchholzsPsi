/-! 拡張 Buchholz の ψ の表記系の項・順序・標準形 `isNF`・`dom`・`fund` の定義と、
標準形の上で `<` と `fundStep` が整礎なこと。

定義は P進大好きbot, Ordinal Notation Associated to Extended Buchholz's OCF (2019) と、
みずどら, EBOCFの順序数表記と標準形判定 (2024) による。`fund` は後続の引数の場合に、記事より番号が一つ進んでいる。
整礎性は T. Arai, Wellfoundedness proof with the maximal distinguished set (arXiv:2211.08619) の方法による。
`D.agree` が Prop 3.13、`W_A`・`W_of_A` が Prop 3.14 にあたる。 -/

namespace ExtendedBuchholz

inductive T where
| Z
| P (s0 s1 s2 : T)
deriving DecidableEq

open T

def lt : T → T → Prop
| _, Z => False
| Z, _ => True
| P s0 s1 s2, P t0 t1 t2 => lt s0 t0 ∨ s0 = t0 ∧ (lt s1 t1 ∨ s1 = t1 ∧ lt s2 t2)

instance : LT T := ⟨lt⟩

instance : LE T := ⟨fun s t => s < t ∨ s = t⟩

instance decLt : ∀ s t : T, Decidable (s < t)
| Z, Z | P _ _ _, Z => .isFalse id
| Z, P _ _ _ => .isTrue trivial
| P s0 s1 s2, P t0 t1 t2 =>
  have := decLt s0 t0; have := decLt s1 t1; have := decLt s2 t2
  inferInstanceAs (Decidable (_ ∨ _ ∧ (_ ∨ _ ∧ _)))

def iter (F : T → T) : T → T
| Z => F Z
| P _ _ s2 => F (iter F s2)

inductive Cof where
| zero
| one
| om
| Om (l : T)

/-- `dom s` と `fund s` の組。 -/
def df : T → Cof × (T → T)
| Z => (.zero, fun _ => Z)
| P s0 s1 Z =>
  match df s1 with
  | (.zero, _) =>
    match df s0 with
    | (.zero, _) => (.one, fun _ => Z)
    | (.one, f) => (.Om (f Z), id)
    | (d, f) => (d, fun t => P (f t) Z Z)
  | (.one, f) => (.om, iter (P s0 (f Z)))
  | (.om, f) => (.om, fun t => P s0 (f t) Z)
  | (.Om l, f) =>
    if l < s0 then (.Om l, fun t => P s0 (f t) Z)
    else (.om, fun t => P s0 (iter (fun x => f (P l x Z)) t) Z)
| P s0 s1 s2 => ((df s2).1, fun t => P s0 s1 ((df s2).2 t))

def dom (s : T) : Cof := (df s).1

def fund (s : T) : T → T := (df s).2

def index_Prop (l : T) : T → Prop
| Z => True
| P s0 _ s2 => s0 ≤ l ∧ index_Prop l s2

/-- `G u t` の元がすべて `S` を満たす。 -/
def B (u : T) (S : T → Prop) : T → Prop
| Z => True
| P s0 s1 s2 => B u S s2 ∧ (u ≤ s0 → S s1 ∧ B u S s0 ∧ B u S s1)

def isNF : T → Prop
| Z => True
| P s0 s1 s2 => isNF s0 ∧ isNF s1 ∧ isNF s2 ∧ B s0 (· < s1) s1 ∧ s2 < P s0 s1 s2

def fundStep (b a : T) : Prop :=
  a ≠ Z ∧ ∃ t : T, (∀ m, dom a = .Om m → index_Prop m t) ∧ b = fund a t

namespace T

theorem not_lt_Z (t : T) : ¬ t < Z := by cases t <;> exact id

theorem Z_le : ∀ t : T, Z ≤ t
| Z => .inr rfl
| P _ _ _ => .inl trivial

theorem lt_P {a b c a' b' c' : T} :
    P a b c < P a' b' c' ↔ a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c < c') := .rfl

theorem irrefl : ∀ t : T, ¬ t < t
| Z => id
| P a b c => by simp [lt_P, irrefl a, irrefl b, irrefl c]

theorem trans : ∀ {s t u : T}, s < t → t < u → s < u
| _, Z, _, h, _ | _, _, Z, _, h => (not_lt_Z _ h).elim
| Z, P _ _ _, P _ _ _, _, _ => trivial
| P _ _ _, P _ _ _, P _ _ _, h, h' => by
  rw [lt_P] at *
  obtain h | ⟨rfl, h | ⟨rfl, h⟩⟩ := h <;> obtain h' | ⟨rfl, h' | ⟨rfl, h'⟩⟩ := h' <;>
    simp [*, trans h]

theorem total : ∀ s t : T, s < t ∨ t ≤ s
| Z, Z => .inr (.inr rfl)
| Z, P _ _ _ => .inl trivial
| P _ _ _, Z => .inr (.inl trivial)
| P a b c, P a' b' c' => by
  obtain h | h | rfl := total a a' <;> simp [lt_P, LE.le, *]
  obtain h | h | rfl := total b b' <;> simp [*]
  obtain h | h | rfl := total c c' <;> simp [*]

theorem s0_lt : ∀ a b c : T, a < P a b c
| Z, _, _ => trivial
| P x y z, _, _ => .inl (s0_lt x y z)

theorem le_lt {s t u : T} (h : s ≤ t) (h' : t < u) : s < u := h.elim (trans · h') (· ▸ h')

theorem lt_le {s t u : T} (h : s < t) (h' : t ≤ u) : s < u := h'.elim (trans h) (· ▸ h)

theorem le_le {s t u : T} (h : s ≤ t) (h' : t ≤ u) : s ≤ u := h'.elim (.inl <| le_lt h ·) (· ▸ h)

theorem absurd_le {p : Prop} {s t : T} (h : s < t) (h' : t ≤ s) : p := (irrefl _ (lt_le h h')).elim

theorem lt_P1 {a b b' c c' : T} (h : b < b') : P a b c < P a b' c' := .inr ⟨rfl, .inl h⟩

theorem lt_P2 {a b c c' : T} (h : c < c') : P a b c < P a b c' := .inr ⟨rfl, .inr ⟨rfl, h⟩⟩

theorem B_mono {u u' : T} {S S' : T → Prop} (H : ∀ x, S x → S' x) :
    ∀ {t : T}, B u S t → (hu : u ≤ u' := by exact .inr rfl) → B u' S' t
| Z, _, _ => trivial
| P _ _ _, ⟨h, h'⟩, hu => ⟨B_mono H h hu, fun k =>
  have ⟨h1, h2, h3⟩ := h' (le_le hu k)
  ⟨H _ h1, B_mono H h2 hu, B_mono H h3 hu⟩⟩

def lv : T → T
| Z => Z
| P a _ _ => a

/-- 添字が `a` 以下の段での閉包。`b ≤ a` のどの `b` でも、`t` の成分のうち添字が `b` 未満のものは `X` に入る。 -/
def C (X : T → Prop) : T → T → Prop
| _, Z => True
| a, P u e f => isNF (P u e f) ∧ (u < a → X (P u e f)) ∧
  ∀ b, b ≤ a → b ≤ u → C X b u ∧ C X b e ∧ C X b f

def A (K : T → Prop) (t : T) : Prop := K t ∧ Acc (fun x y => K x ∧ x < y) t

/-- `X` は添字が `a` 未満のところで「`t ∈ X` ↔ `t` は `C X (lv t)` の整礎部分に入る」を満たす。 -/
inductive D (X : T → Prop) : T → Prop where
| mk {a : T} : X Z → (∀ t, lv t < a → (X t ↔ A (C X (lv t)) t)) →
    (∀ u, u < a → X u → D X u) → D X a

/-- `D` を満たす集合の合併。標準形はすべて `W` に入る（`W_of_isNF`）。 -/
def W (t : T) : Prop := ∃ X, D X (lv t) ∧ A (C X (lv t)) t

theorem lv_mono : ∀ {s t : T}, s < t → lv s ≤ lv t
| _, Z, h => (not_lt_Z _ h).elim
| Z, _, _ => Z_le _
| P _ _ _, P _ _ _, h => h.imp id And.left

theorem C_congr {X Y : T → Prop} {a : T} (h : ∀ t, lv t < a → (X t ↔ Y t)) : C X a = C Y a := by
  funext t
  induction t generalizing a with
  | Z => rfl
  | P u e f hu he hf =>
    refine propext (and_congr .rfl (and_congr (forall_congr' (h (P u e f))) ?_))
    refine forall_congr' fun b => forall_congr' fun hb => ?_
    have h t ht := h t (lt_le ht hb)
    rw [hu h, he h, hf h]

theorem lv_mem {X : T → Prop} (hZ : X Z) : ∀ {t : T}, C X (lv t) t → X (lv t)
| Z, _ | P Z _ _, _ => hZ
| P (P u e f) _ _, h => (h.2.2 _ (.inr rfl) (.inr rfl)).1.2.1 (s0_lt u e f)

theorem D.mono {X : T → Prop} {a b : T} (hb : b < a) : D X a → D X b
| .mk hZ h h' => .mk hZ (fun t ht => h t (trans ht hb)) fun u hu => h' u (trans hu hb)

theorem D.agree {X Y : T → Prop} {u : T} (hX : D X u) (hY : D Y u) :
    ∀ y, lv y < u → (X y ↔ Y y) := by
  induction hX with
  | @mk u hZ hX _ ih =>
    have ⟨hZ', hY', _⟩ := hY
    have key y (h : lv y < u) (hy : X (lv y)) : X y ↔ Y y := by
      rw [hX y h, hY' y h, C_congr (ih _ h hy (hY.mono h))]
    intro y
    induction y with
    | Z => exact fun _ => iff_of_true hZ hZ'
    | P v e f hv => exact fun h => ⟨fun k => (key _ h (lv_mem hZ ((hX _ h).1 k).1)).1 k, fun k =>
        have hv := (hv (le_lt (lv_mono (s0_lt v e f)) h)).2 (lv_mem hZ' ((hY' _ h).1 k).1)
        (key _ h hv).2 k⟩

theorem W_A {t : T} : W t → A (C W (lv t)) t := by
  intro ⟨X, hD, h⟩
  have ⟨_, hX, _⟩ := hD
  rw [C_congr (Y := X)]
  · exact h
  · exact fun s hs => ⟨fun ⟨Y, hY, k⟩ => by rwa [hX s hs, C_congr ((hD.mono hs).agree hY)],
      fun k => ⟨X, hD.mono hs, (hX s hs).1 k⟩⟩

theorem W_C (a : T) : ∀ {t : T}, W t → C W a t
| Z, _ => trivial
| P _ _ _, h =>
  have ⟨h1, _, h2⟩ := (W_A h).1
  ⟨h1, fun _ => h, fun b _ hb => h2 b hb hb⟩

theorem W_acc {t : T} (h : W t) : Acc (fun x y => W x ∧ x < y) t :=
  Subrelation.accessible (fun ⟨hx, h⟩ => ⟨W_C _ hx, h⟩) (W_A h).2

theorem W_Z : W Z := ⟨fun _ => True, .mk trivial (fun _ h => (not_lt_Z _ h).elim)
  fun _ h => (not_lt_Z _ h).elim, trivial, _, fun _ h => (not_lt_Z _ h.2).elim⟩

theorem W_of_A {t : T} (h : A (C W (lv t)) t) : W t := by
  have key u (hu : W u) : D W u := by
    induction W_acc hu with
    | intro u _ ih => exact .mk W_Z (fun s hs => ⟨W_A, fun k =>
        have h := lv_mem W_Z k.1
        ⟨W, ih _ ⟨h, hs⟩ h, k⟩⟩) fun v hv h => ih v ⟨h, hv⟩ h
  exact ⟨W, key _ (lv_mem W_Z h.1), h⟩

theorem W_P {b : T} (hb : W b) : ∀ {a c}, W a → W c → isNF (P a b c) → W (P a b c) := by
  induction W_acc hb with
  | intro b _ ihb =>
  intro a c ha hc hN
  induction W_acc hc with
  | intro c _ ihc =>
  have key y : C W a y → (B a (· < b) y → y < b → W y) ∧ (y < P a b c → W y) := by
    induction y with
    | Z => exact fun _ => ⟨fun _ _ => W_Z, fun _ => W_Z⟩
    | P u e f hu he hf =>
      intro ⟨hy, h', h⟩
      refine (total u a).elim (fun k => ⟨fun _ _ => h' k, fun _ => h' k⟩) fun hu' => ?_
      have ⟨h1, h2, h3⟩ := h a (.inr rfl) hu'
      have he := (he h2).1
      constructor
      · intro hB hs
        have ⟨k1, k2, k3⟩ := hB.2 hu'
        exact ihb e ⟨he k3 k1, k1⟩ (he k3 k1) ((hu h1).1 k2 (trans (s0_lt u e f) hs))
          ((hf h3).1 hB.1 (trans hy.2.2.2.2 hs)) hy
      · intro hs
        have hf' := (hf h3).2 (trans hy.2.2.2.2 hs)
        obtain k | ⟨rfl, k | ⟨rfl, k⟩⟩ := hs
        · exact absurd_le k hu'
        · have he := he (B_mono (fun _ h => trans h k) hy.2.2.2.1) k
          exact ihb e ⟨he, k⟩ he ha hf' hy
        · exact ihc f ⟨hf', k⟩ hf' hy
  refine W_of_A ⟨⟨hN, (absurd_le · (.inr rfl)), fun d _ _ => ⟨W_C d ha, W_C d hb, W_C d hc⟩⟩,
    _, ?_⟩
  intro x ⟨hC, hx⟩
  induction W_acc ((key x hC).2 hx) with
  | intro x _ ih =>
    exact ⟨_, fun y ⟨hC, hy⟩ => ih y ⟨(key y hC).2 (trans hy hx), hy⟩ hC (trans hy hx)⟩

theorem W_of_isNF : ∀ {t : T}, isNF t → W t
| Z, _ => W_Z
| P _ _ _, h => W_P (W_of_isNF h.2.1) (W_of_isNF h.1) (W_of_isNF h.2.2.1) h

theorem _root_.ExtendedBuchholz.wf_NF : WellFounded fun a b : {t : T // isNF t} => a.1 < b.1 :=
  ⟨fun t => Subrelation.accessible (fun {a _} h => ⟨W_of_isNF a.2, h⟩)
    (InvImage.accessible Subtype.val (W_acc (W_of_isNF t.2)))⟩

/-- 1 段の枠 `P □ Z Z`・`P a □ Z`・`P a b □` の合成のうち、`dom` が `d` のまま外へ伝わるもの。 -/
inductive Fr (d : Cof) : (T → T) → Prop where
| hole : Fr d fun v => v
| c0 {h} : d ≠ .one → Fr d h → Fr d fun v => P (h v) Z Z
| c1 {a h} : d ≠ .one → (∀ l, d = .Om l → l < a) → Fr d h → Fr d fun v => P a (h v) Z
| c2 {a b h} : Fr d h → Fr d fun v => P a b (h v)

/-- `fund` が実際に書き換える部分項の、4 通りの形。 -/
inductive Sh : T → Cof → (T → T) → Prop where
| one : Sh (P Z Z Z) .one fun _ => Z
| Om {k} : Fr .one k → Sh (P (k (P Z Z Z)) Z Z) (.Om (k Z)) fun v => v
| succ {a k} : Fr .one k → Sh (P a (k (P Z Z Z)) Z) .om (iter (P a (k Z)))
| lim {a k h} : Fr .one k → Fr (.Om (k Z)) h → a ≤ k Z →
    Sh (P a (h (P (k (P Z Z Z)) Z Z)) Z) .om fun v => P a (iter (fun x => h (P (k Z) x Z)) v) Z

theorem sh : ∀ s, s ≠ Z → ∃ c g h, Sh c (dom s) g ∧ Fr (dom s) h ∧ s = h c ∧
    fund s = fun t => h (g t)
| Z, h => absurd rfl h
| P a b (P x y z), _ =>
  have ⟨c, g, h, h1, h2, h3, h4⟩ := sh (P x y z) nofun
  ⟨c, g, _, h1, .c2 h2, congrArg (P a b) h3, funext fun t => congrArg (P a b) (congrFun h4 t)⟩
| P Z Z Z, _ => ⟨_, _, _, .one, .hole, rfl, rfl⟩
| P (P x y z) Z Z, _ => by
  obtain ⟨c, g, h, h1, h2, h3, h4⟩ := sh (P x y z) nofun
  rw [h3] at h1 h2 h4 ⊢
  simp only [dom, fund, df] at h1 h2 h4 ⊢
  generalize df (h c) = p at *
  obtain ⟨_ | _ | _ | _, f⟩ := p <;> cases h4
  · cases h1
  · cases h1; exact ⟨_, _, _, .Om h2, .hole, rfl, rfl⟩
  all_goals exact ⟨c, g, _, h1, .c0 nofun h2, rfl, rfl⟩
| P a (P x y z) Z, _ => by
  obtain ⟨c, g, h, h1, h2, h3, h4⟩ := sh (P x y z) nofun
  rw [h3] at h1 h2 h4 ⊢
  simp only [dom, fund, df] at h1 h2 h4 ⊢
  generalize df (h c) = p at *
  obtain ⟨_ | _ | _ | l, f⟩ := p <;> cases h4
  · cases h1
  · cases h1; exact ⟨_, _, _, .succ h2, .hole, rfl, rfl⟩
  · exact ⟨c, g, _, h1, .c1 nofun nofun h2, rfl, rfl⟩
  · by_cases k : l < a <;> simp only [k, ite_true, ite_false]
    · exact ⟨c, g, _, h1, .c1 nofun (fun | _, rfl => k) h2, rfl, rfl⟩
    · cases h1; exact ⟨_, _, _, .lim ‹_› h2 ((total _ _).resolve_left k), .hole, rfl, rfl⟩

theorem Fr.mono {d : Cof} {h : T → T} (hf : Fr d h) {x y : T} (hxy : x < y) : h x < h y := by
  induction hf with
  | hole => exact hxy
  | c0 _ _ ih => exact .inl ih
  | c1 _ _ _ ih => exact lt_P1 ih
  | c2 _ ih => exact lt_P2 ih

theorem Sh.lt {s t : T} {d : Cof} {g : T → T} (h : Sh s d g)
    (ht : ∀ l, d = .Om l → index_Prop l t) : g t < s := by
  cases h with
  | one => trivial
  | Om hk => cases t with
    | Z => trivial
    | P => exact .inl (le_lt (ht _ rfl).1 (hk.mono trivial))
  | succ hk => cases t <;> exact lt_P1 (hk.mono trivial)
  | lim hk hf _ => cases t <;> exact lt_P1 (hf.mono (.inl (hk.mono trivial)))

theorem _root_.ExtendedBuchholz.fundStep_lt {a b : T} : fundStep b a → b < a := by
  intro ⟨h0, t, ht, hb⟩
  have ⟨c, g, h, h1, h2, h3, h4⟩ := sh a h0
  rw [hb, h4, h3]
  exact h2.mono (h1.lt ht)

theorem _root_.ExtendedBuchholz.fundStep_wellFounded :
    WellFounded fun b a : {t : T // isNF t} => fundStep b.1 a.1 :=
  Subrelation.wf fundStep_lt wf_NF

end T

#print axioms wf_NF
#print axioms fundStep_wellFounded

end ExtendedBuchholz
