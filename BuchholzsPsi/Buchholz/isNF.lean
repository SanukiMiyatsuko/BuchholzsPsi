import BuchholzsPsi.Buchholz.WellFounded

/-! 順序 `<` と標準形 `isNF` の定義、標準形の上での `fund` の性質: 標準形で閉じること、共終性、
バッハマン性、`<` と `fundStep` の推移閉包の同値、正規関数であること。

`G`・`isNF` は W. Buchholz, A new system of proof-theoretic ordinal functions (1986) の 2 節の G_u と OT。
標準形で閉じること（`isNF_fund`）は同じ論文の Lemma 3.3 で、`K` は ◁_z に、
`G_lt`・`K_P1`・`K_P2`・`K_Om`・`K_om` は Lemma 3.4〜3.6 にあたる。共終性とバッハマン性はこの論文にはない。 -/

namespace Buchholz

open T

section NF

def lt : T → T → Prop
| _, Z => False
| Z, _ => True
| P s0 s1 s2, P t0 t1 t2 => s0 < t0 ∨ s0 = t0 ∧ (lt s1 t1 ∨ s1 = t1 ∧ lt s2 t2)

instance : LT T := ⟨lt⟩

instance : LE T := ⟨fun s t => s < t ∨ s = t⟩

def G (u : Nat) (x : T) : T → Prop
| Z => False
| P s0 s1 s2 => u ≤ s0 ∧ (x = s1 ∨ G u x s1) ∨ G u x s2

def isNF : T → Prop
| Z => True
| P s0 s1 s2 => isNF s1 ∧ isNF s2 ∧ (∀ x, G s0 x s1 → x < s1) ∧ s2 < P s0 s1 s2

def Tr (x b y d : T) : Prop :=
  (d < y → b < x) ∧ (x < b → (y < d → ∀ u, y ≤ fund d u) → ∀ u, x ≤ fund b u)

def Bach (f : T → T) (b : T) : Prop :=
  (∃ t, b < f t) ∧ ∀ t, f t < b → ∀ u, f t ≤ fund b u

def K (u : Nat) (b a z : T) : Prop :=
  ∀ e, b ≤ e → e ≤ a → ∀ x, G u x b → G u x z ∨ ∃ y, G u y e ∧ x ≤ y

theorem lt_P {s0 t0 : Nat} {s1 s2 t1 t2 : T} :
    P s0 s1 s2 < P t0 t1 t2 ↔ s0 < t0 ∨ s0 = t0 ∧ (s1 < t1 ∨ s1 = t1 ∧ s2 < t2) := .rfl

theorem not_lt_Z (t : T) : ¬ t < Z := by cases t <;> exact id

theorem Z_le : ∀ t : T, Z ≤ t
| Z => .inr rfl
| P _ _ _ => .inl trivial

theorem lt_P1 {s0 : Nat} {s1 s2 t1 t2 : T} (h : s1 < t1) : P s0 s1 s2 < P s0 t1 t2 :=
  .inr ⟨rfl, .inl h⟩

theorem lt_P2 {s0 : Nat} {s1 s2 t2 : T} (h : s2 < t2) : P s0 s1 s2 < P s0 s1 t2 :=
  .inr ⟨rfl, .inr ⟨rfl, h⟩⟩

theorem T_lt_irrefl : ∀ t : T, ¬ t < t
| Z => id
| P _ s1 s2 => by simp [lt_P, T_lt_irrefl s1, T_lt_irrefl s2]

theorem T_lt_trans : ∀ {s t u : T}, s < t → t < u → s < u
| _, Z, _, h, _ => absurd h (not_lt_Z _)
| _, _, Z, _, h => absurd h (not_lt_Z _)
| Z, P _ _ _, P _ _ _, _, _ => trivial
| P _ _ _, P _ _ _, P _ _ _, h, h' => by
  rw [lt_P] at *
  obtain h | ⟨rfl, h | ⟨rfl, h⟩⟩ := h <;> obtain h' | ⟨rfl, h' | ⟨rfl, h'⟩⟩ := h' <;>
    try simp [*]
  · exact .inl (Nat.lt_trans h h')
  · exact .inl (T_lt_trans h h')
  · exact .inr (T_lt_trans h h')

theorem T_lt_total : ∀ s t : T, s < t ∨ s = t ∨ t < s
| Z, Z => .inr (.inl rfl)
| Z, P _ _ _ => .inl trivial
| P _ _ _, Z => .inr (.inr trivial)
| P s0 s1 s2, P t0 t1 t2 => by
  obtain h | rfl | h := Nat.lt_trichotomy s0 t0 <;> simp [lt_P, *]
  obtain h | rfl | h := T_lt_total s1 t1 <;> simp [*, T_lt_irrefl, T_lt_total s2 t2]

theorem lt_P_Z_cases {s0 : Nat} {s1 : T} : ∀ {b : T}, b < P s0 s1 Z →
    (∀ x y, b < P s0 x y) ∨ ∃ b1 b2, b = P s0 b1 b2 ∧ b1 < s1
| Z, _ => .inl fun _ _ => trivial
| P _ _ _, .inl h => .inl fun _ _ => .inl h
| P _ b1 b2, .inr ⟨rfl, .inl h⟩ => .inr ⟨b1, b2, rfl, h⟩
| P _ _ _, .inr ⟨rfl, .inr ⟨_, h⟩⟩ => absurd h (not_lt_Z _)

theorem lt_P_cases {s0 : Nat} {s1 s2 : T} : ∀ {b : T}, b < P s0 s1 s2 →
    (∀ x, b < P s0 s1 x) ∨ ∃ b2, b = P s0 s1 b2 ∧ b2 < s2
| Z, _ => .inl fun _ => trivial
| P _ _ _, .inl h => .inl fun _ => .inl h
| P _ _ _, .inr ⟨rfl, .inl h⟩ => .inl fun _ => lt_P1 h
| P _ _ b2, .inr ⟨rfl, .inr ⟨rfl, h⟩⟩ => .inr ⟨b2, rfl, h⟩

theorem le_P1 {s0 : Nat} {s1 t1 : T} : ∀ {t2 : T}, s1 ≤ t1 → P s0 s1 Z ≤ P s0 t1 t2
| _, .inl h => .inl (lt_P1 h)
| Z, .inr rfl => .inr rfl
| P _ _ _, .inr rfl => .inl (lt_P2 trivial)

theorem le_P2 {s0 : Nat} {s1 s2 t2 : T} (h : s2 ≤ t2) : P s0 s1 s2 ≤ P s0 s1 t2 :=
  h.imp lt_P2 (congrArg _)

theorem dom_zero : ∀ {s : T}, dom s = .zero → s = Z
| Z, _ => rfl
| P s0 s1 Z, h => by
  cases s0 <;> cases hd : dom s1 <;> simp [dom, hd] at h <;> split at h <;> cases h
| P _ _ (P t0 t1 t2), h => nomatch @dom_zero (P t0 t1 t2) h

theorem fund_P_Z {s0 : Nat} {s1 : T} (h : s1 ≠ Z) (t : T) :
    ∃ u v, fund (P s0 s1 Z) t = P s0 (fund s1 u) v ∧
      ((∀ m, dom (P s0 s1 Z) = .Om m → index_Prop m t) → ∀ m, dom s1 = .Om m → index_Prop m u) := by
  cases hd : dom s1 with
  | zero => exact absurd (dom_zero hd) h
  | one => cases t <;> exact ⟨_, _, by simp [fund, hd, iter]; exact ⟨rfl, rfl⟩, nofun⟩
  | om => exact ⟨_, _, by simp [fund, hd]; exact ⟨rfl, rfl⟩, nofun⟩
  | Om l =>
    by_cases hl : s0 ≤ l
    · cases t <;> exact ⟨_, _, by simp [fund, hd, hl, iter]; exact ⟨rfl, rfl⟩,
        fun _ _ e => by cases e; exact index_Prop_P.mpr ⟨Nat.le_refl l, trivial⟩⟩
    · exact ⟨_, _, by simp [fund, hd, hl]; exact ⟨rfl, rfl⟩, by simp [dom, hd, hl]⟩

theorem fundStep_lt : ∀ {b a : T}, fundStep b a → b < a
| _, Z, h => absurd rfl h.1
| _, P 0 Z Z, ⟨_, _, _, rfl⟩ => trivial
| _, P (l + 1) Z Z, ⟨_, Z, _, rfl⟩ => trivial
| _, P (l + 1) Z Z, ⟨_, P _ _ _, h, rfl⟩ => .inl (Nat.lt_succ_of_le (index_Prop_P.mp (h l rfl)).1)
| _, P s0 (P _ _ _) Z, ⟨_, t, ht, rfl⟩ => by
  obtain ⟨u, v, e, hu⟩ := fund_P_Z (s0 := s0) (s1 := P _ _ _) nofun t
  rw [e]
  exact lt_P1 (fundStep_lt ⟨nofun, u, hu ht, rfl⟩)
| _, P _ _ (P _ _ _), ⟨_, t, ht, rfl⟩ => lt_P2 (fundStep_lt ⟨nofun, t, ht, rfl⟩)

theorem dom_one : ∀ {a b : T}, dom a = .one → b < a → b ≤ fund a Z
| _, Z, _, _ => Z_le _
| P s0 s1 Z, P b0 b1 b2, ha, h => by
  cases s0 <;> cases hd : dom s1 <;> simp [dom, hd] at ha <;> try split at ha <;> cases ha
  simp [lt_P, dom_zero hd, not_lt_Z] at h
| P _ _ (P t0 t1 t2), _, ha, h => by
  obtain h | ⟨_, rfl, h'⟩ := lt_P_cases h
  · exact .inl (h _)
  · exact le_P2 (@dom_one (P t0 t1 t2) _ ha h')

theorem Tr_trans {x b y d z e : T} (h : Tr x b y d) (h' : Tr y d z e) : Tr x b z e :=
  ⟨h.1 ∘ h'.1, fun hx hz => h.2 hx fun hy => h'.2 hy hz⟩

theorem Tr_P1 {s0 : Nat} {x b1 b2 : T} : Tr (P s0 x Z) (P s0 b1 b2) x b1 := by
  refine ⟨lt_P1, fun h h' u => ?_⟩
  have h := (h.resolve_left (Nat.lt_irrefl _)).2
  cases b2 with
  | Z =>
    have h := h.resolve_right fun h => not_lt_Z _ h.2
    obtain ⟨v, w, e, -⟩ := fund_P_Z (s0 := s0) (fun e => not_lt_Z x (e ▸ h)) u
    exact e ▸ le_P1 (h' h v)
  | P => exact le_P1 (h.imp id And.left)

theorem Tr_P2 {s0 : Nat} {s1 x b2 : T} : Tr (P s0 s1 x) (P s0 s1 b2) x b2 := by
  refine ⟨lt_P2, fun h h' u => ?_⟩
  have h : x < b2 := by simpa [lt_P, T_lt_irrefl] using h
  cases b2 with
  | Z => exact absurd h (not_lt_Z _)
  | P => exact le_P2 (h' h u)

theorem Om_ind {m : Nat} {X : T → (T → T) → Prop} (h0 : X (P (m + 1) Z Z) id)
    (h1 : ∀ {s0 s1 f}, m < s0 → X s1 f → X (P s0 s1 Z) fun t => P s0 (f t) Z)
    (h2 : ∀ {s0 s1 s2 f}, X s2 f → X (P s0 s1 s2) fun t => P s0 s1 (f t)) :
    ∀ {a : T}, dom a = .Om m → X a (fund a)
| P s0 s1 Z, hd => by
  simp only [dom, ite_true] at hd
  split at hd <;> rename_i h
  · cases s0 <;> cases hd
    cases dom_zero h
    exact h0
  · split at hd <;> cases hd
    rename_i hl
    rw [show fund (P s0 s1 Z) = fun t => P s0 (fund s1 t) Z
      from funext fun t => by simp [fund, h, hl]]
    exact h1 (Nat.lt_of_not_le hl) (Om_ind h0 h1 h2 h)
  · cases hd
| P _ _ (P t0 t1 t2), hd => h2 (@Om_ind m X h0 h1 h2 (P t0 t1 t2) hd)

theorem fund_mono {m : Nat} {a x y : T} (hd : dom a = .Om m) (h : x < y) : fund a x < fund a y :=
  Om_ind (X := fun _ f => f x < f y) h (fun _ => lt_P1) lt_P2 hd

theorem iter_lt {F : T → T} (h0 : Z < F Z) (h : ∀ {x y}, x < y → F x < F y) (u : Nat) (v : T) :
    ∀ t, iter F t < iter F (P u v t)
| Z => h h0
| P _ _ t => h (iter_lt h0 h _ _ t)

theorem fund_om_lt (u : Nat) (v t : T) : ∀ {a : T}, dom a = .om → fund a t < fund a (P u v t)
| P s0 s1 Z, ha => by
  cases hd : dom s1 with
  | zero => cases s0 <;> simp [dom, hd] at ha
  | one => simpa [fund, hd] using iter_lt (F := P s0 (fund s1 Z)) trivial lt_P2 u v t
  | om => simpa [fund, hd] using lt_P1 (fund_om_lt u v t hd)
  | Om l =>
    have hl : s0 ≤ l := by simpa [dom, hd] using ha
    have hF {x y} (h : x < y) : fund s1 (P l x Z) < fund s1 (P l y Z) := fund_mono hd (lt_P1 h)
    have h0 : Z < fund s1 (P l Z Z) := (Z_le _).resolve_right fun h =>
      not_lt_Z (fund s1 Z) (h.symm.subst (motive := (fund s1 Z < ·)) (fund_mono hd trivial))
    simpa [fund, hd, hl] using lt_P1 (iter_lt h0 hF u v t)
| P _ _ (P t0 t1 t2), ha => lt_P2 (@fund_om_lt u v t (P t0 t1 t2) ha)

theorem fund_Om {m : Nat} {s x : T} (hd : dom s = .Om m) : x < s →
    (∀ v, x < fund s (P m v Z)) ∨ ∃ y, G m y x ∧ ∀ v, Tr (fund s (P m v Z)) x v y := by
  refine Om_ind (X := fun s f => ∀ {x}, x < s →
    (∀ v, x < f (P m v Z)) ∨ ∃ y, G m y x ∧ ∀ v, Tr (f (P m v Z)) x v y) ?_ ?_ ?_ hd
  · intro x h
    cases x with
    | Z => exact .inl fun _ => trivial
    | P x0 x1 x2 =>
      have h : x0 < m + 1 := by simpa [lt_P, not_lt_Z] using h
      obtain h | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)
      · exact .inl fun _ => .inl h
      · exact .inr ⟨x1, .inl ⟨Nat.le_refl _, .inl rfl⟩, fun _ => Tr_P1⟩
  · intro s0 s1 f hm ih x h
    obtain h | ⟨x1, x2, rfl, h'⟩ := lt_P_Z_cases h
    · exact .inl fun _ => h _ _
    · exact (ih h').imp (fun h v => lt_P1 (h v)) fun ⟨y, hy, H⟩ =>
        ⟨y, .inl ⟨Nat.le_of_lt hm, .inr hy⟩, fun v => Tr_trans Tr_P1 (H v)⟩
  · intro s0 s1 s2 f ih x h
    obtain h | ⟨_, rfl, h'⟩ := lt_P_cases h
    · exact .inl fun _ => h _
    · exact (ih h').imp (fun h v => lt_P2 (h v)) fun ⟨y, hy, H⟩ =>
        ⟨y, .inr hy, fun v => Tr_trans Tr_P2 (H v)⟩

theorem Bach_of_lt {f : T → T} {b : T} (h : ∀ t, b < f t) : Bach f b :=
  ⟨⟨Z, h Z⟩, fun t ht => absurd (T_lt_trans ht (h t)) (T_lt_irrefl _)⟩

theorem Bach_iter_of_lt {F : T → T} {b : T} (h : ∀ t, b < F t) : Bach (iter F) b :=
  Bach_of_lt fun t => by cases t <;> exact h _

theorem Bach_of_Tr {f g : T → T} {b d : T} (H : ∀ t, Tr (f t) b (g t) d) (h : Bach g d) :
    Bach f b :=
  ⟨h.1.imp fun t => (H t).1, fun t ht => (H t).2 ht (h.2 t)⟩

theorem Bach_iter {F : T → T} {b d : T} (H : ∀ t, Tr (F t) b t d) (h : Bach (iter F) d) :
    Bach (iter F) b := by
  refine ⟨h.1.elim fun t ht => ⟨P 0 Z t, (H _).1 ht⟩, fun t ht => ?_⟩
  cases t with
  | Z => exact (H Z).2 ht fun _ _ => Z_le _
  | P _ _ t => exact (H _).2 ht (h.2 t)

theorem Bach_iter_Om {s : T} {m : Nat} (hd : dom s = .Om m) :
    ∀ {x : T}, (∀ y, G m y x → y < s) → ∀ y, G m y x → Bach (iter fun x => fund s (P m x Z)) y
| P _ _ _, h, y, .inr hy => Bach_iter_Om hd (fun y hy => h y (.inr hy)) y hy
| P _ _ _, h, y, .inl ⟨hm, .inr hy⟩ => Bach_iter_Om hd (fun y hy => h y (.inl ⟨hm, .inr hy⟩)) y hy
| P _ x1 _, h, _, .inl ⟨hm, .inl rfl⟩ => by
  obtain H | ⟨y, hy, H⟩ := fund_Om hd (h x1 (.inl ⟨hm, .inl rfl⟩))
  · exact Bach_iter_of_lt H
  · exact Bach_iter H (Bach_iter_Om hd (fun y hy => h y (.inl ⟨hm, .inr hy⟩)) y hy)

theorem Bach_iter_P {s0 : Nat} {c : T} : ∀ {b : T}, b < P s0 c b → Bach (iter (P s0 c)) b
| Z, _ => Bach_iter_of_lt fun _ => trivial
| P _ _ _, .inl h => Bach_iter_of_lt fun _ => .inl h
| P _ _ _, .inr ⟨rfl, .inl h⟩ => Bach_iter_of_lt fun _ => lt_P1 h
| P _ _ _, .inr ⟨rfl, .inr ⟨rfl, h⟩⟩ => Bach_iter (fun _ => Tr_P2) (Bach_iter_P h)

theorem G_mono {u v : Nat} (h : u ≤ v) {x : T} : ∀ {t : T}, G v x t → G u x t
| P _ _ _, .inl ⟨h', hx⟩ => .inl ⟨Nat.le_trans h h', hx.imp id (G_mono h)⟩
| P _ _ _, .inr hx => .inr (G_mono h hx)

theorem Bach_fund : ∀ {a b : T}, dom a = .om → isNF b → b < a → Bach (fund a) b
| P s0 s1 Z, b, ha, hb, h => by
  have h1 : s1 ≠ Z := by rintro rfl; cases s0 <;> cases ha
  obtain h | ⟨b1, b2, rfl, h'⟩ := lt_P_Z_cases h
  · exact Bach_of_lt fun t => by obtain ⟨_, _, e, _⟩ := fund_P_Z h1 t; exact e ▸ h _ _
  cases hd : dom s1 with
  | zero => exact absurd (dom_zero hd) h1
  | one =>
    rw [show fund (P s0 s1 Z) = iter (P s0 (fund s1 Z)) from funext fun t => by simp [fund, hd]]
    exact Bach_iter_P ((dom_one hd h').elim lt_P1 fun e => e ▸ lt_P2 hb.2.2.2)
  | om =>
    exact Bach_of_Tr (fun t => by simp only [fund, hd, ite_true]; exact Tr_P1)
      (Bach_fund hd hb.1 h')
  | Om l =>
    have hl : s0 ≤ l := by simpa [dom, hd] using ha
    refine Bach_of_Tr (fun t => by simp only [fund, hd, hl, ite_true]; exact Tr_P1)
      (Bach_iter_Om hd (x := P l b1 Z) ?_ b1 (.inl ⟨Nat.le_refl l, .inl rfl⟩))
    rintro y (⟨_, rfl | hy⟩ | hy)
    · exact h'
    · exact T_lt_trans (hb.2.2.1 y (G_mono hl hy)) h'
    · exact hy.elim
| P _ _ (P t0 t1 t2), _, ha, hb, h => by
  obtain h | ⟨_, rfl, h'⟩ := lt_P_cases h
  · exact Bach_of_lt fun _ => h _
  · exact Bach_of_Tr (fun _ => Tr_P2) (@Bach_fund (P t0 t1 t2) _ ha hb.2.1 h')

theorem between {s0 : Nat} {x y w v : T} : ∀ {e : T}, P s0 x w ≤ e → e ≤ P s0 y v →
    ∃ e1 e2, e = P s0 e1 e2 ∧ (x < e1 ∨ x = e1 ∧ w ≤ e2) ∧ (e1 < y ∨ e1 = y ∧ e2 ≤ v)
| Z, h, _ => absurd h (by simp [LE.le, not_lt_Z])
| P e0 e1 e2, h, h' => by
  have le_P {s0 t0 s1 s2 t1 t2} : P s0 s1 s2 ≤ P t0 t1 t2 ↔
      s0 < t0 ∨ s0 = t0 ∧ (s1 < t1 ∨ s1 = t1 ∧ s2 ≤ t2) := by
    simp only [LE.le, lt_P, T.P.injEq, or_assoc, ← and_or_left]
  rw [le_P] at h h'
  obtain h | ⟨rfl, h⟩ := h
  · exact absurd h (h'.elim Nat.lt_asymm fun h => h.1 ▸ Nat.lt_irrefl _)
  · exact ⟨e1, e2, rfl, h, (h'.resolve_left (Nat.lt_irrefl _)).2⟩

theorem K_P1 {u s0 : Nat} {b a z w : T} (h : K u b a z) (hw : ∀ x, G u x w → G u x (P s0 b Z)) :
    K u (P s0 b w) (P s0 a Z) z := by
  intro e h1 h2 x hx
  obtain ⟨e1, e2, rfl, h1, h2⟩ := between h1 h2
  have h1 := h1.imp id And.left
  have hx : G u x (P s0 b Z) := hx.elim .inl (hw x)
  obtain ⟨hu, rfl | hx⟩ | hx := hx
  · exact .inr ⟨e1, .inl ⟨hu, .inl rfl⟩, h1⟩
  · exact (h e1 h1 (h2.imp id And.left) x hx).imp id fun ⟨y, hy, h⟩ => ⟨y, .inl ⟨hu, .inr hy⟩, h⟩
  · exact hx.elim

theorem K_P2 {u s0 : Nat} {s1 b a z : T} (h : K u b a z) : K u (P s0 s1 b) (P s0 s1 a) z := by
  intro e h1 h2 x hx
  obtain ⟨e1, e2, rfl, h | ⟨rfl, h'⟩, h2⟩ := between h1 h2
  · exact absurd h (h2.elim (fun h h' => T_lt_irrefl _ (T_lt_trans h h'))
      fun h => h.1 ▸ T_lt_irrefl _)
  have h3 := (h2.resolve_left (T_lt_irrefl _)).2
  obtain hx | hx := hx
  · exact .inr ⟨x, .inl hx, .inr rfl⟩
  · exact (h e2 h' h3 x hx).imp id fun ⟨y, hy, h⟩ => ⟨y, .inr hy, h⟩

theorem K_Om {u m : Nat} {a : T} (hd : dom a = .Om m) (t : T) : K u (fund a t) a t :=
  Om_ind (X := fun a f => K u (f t) a t) (fun _ _ _ _ => .inl) (fun _ h => K_P1 h nofun) K_P2 hd

theorem G_iter {u s0 : Nat} {c x : T} : ∀ {t : T}, G u x (iter (P s0 c) t) → G u x (P s0 c Z)
| Z, h => h
| P _ _ _, h => h.elim .inl G_iter

theorem Z_lt_fund_Om {m : Nat} {a : T} (hd : dom a = .Om m) (x : T) : Z < fund a (P m x Z) :=
  (Z_le _).resolve_right fun e =>
    not_lt_Z _ (e.symm ▸ fund_mono hd (show Z < P m x Z from trivial))

theorem iter_Om_ind {m : Nat} {s : T} (hd : dom s = .Om m) {X : T → Prop} (h0 : X Z)
    (h : ∀ v, v < fund s (P m v Z) → X v → X (fund s (P m v Z))) (t : T) :
    X (iter (fun x => fund s (P m x Z)) t) :=
  have h1 := Z_lt_fund_Om hd Z
  (iter_ind (F := fun x => fund s (P m x Z)) (X := fun v => v < fund s (P m v Z) ∧ X v)
    ⟨fund_mono hd (lt_P1 h1), h Z h1 h0⟩ (fun v hv => ⟨fund_mono hd (lt_P1 hv.1), h v hv.1 hv.2⟩) t).2

theorem K_om {u : Nat} : ∀ {a : T}, (∀ m, dom a ≠ .Om m) → ∀ t, K u (fund a t) a Z
| Z, _, _ => fun _ _ _ _ h => h.elim
| P s0 s1 Z, ha, t => by
  cases hd : dom s1 with
  | zero =>
    cases dom_zero hd
    cases s0 with
    | zero => exact fun _ _ _ _ h => h.elim
    | succ l => exact absurd rfl (ha l)
  | one =>
    simp only [fund, hd, ite_true]
    have h := K_om (u := u) (a := s1) (by simp [hd]) Z
    cases t with
    | Z => exact K_P1 h nofun
    | P => exact K_P1 h fun _ => G_iter
  | om =>
    simp only [fund, hd, ite_true]
    exact K_P1 (K_om (by simp [hd]) t) nofun
  | Om m =>
    have hl : s0 ≤ m := Decidable.byContradiction fun hl => ha m (by simp [dom, hd, hl])
    simp only [fund, hd, hl, ite_true]
    intro e h1 h2 x hx
    obtain ⟨e1, e2, rfl, h1, h2⟩ := between h1 h2
    obtain ⟨hu, hx⟩ | hx := hx
    · refine .inr (iter_Om_ind hd (X := fun v => v ≤ e1 → ∀ x, x = v ∨ G u x v →
        ∃ y, G u y (P s0 e1 e2) ∧ x ≤ y) ?_ ?_ t (h1.imp id And.left) x hx)
      · exact fun h x hx => ⟨e1, .inl ⟨hu, .inl rfl⟩, hx.elim (· ▸ h) (·.elim)⟩
      · rintro v hv H h x (rfl | hx)
        · exact ⟨e1, .inl ⟨hu, .inl rfl⟩, h⟩
        · obtain (⟨_, hx⟩ | hx) | ⟨y, hy, hxy⟩ := K_Om hd _ e1 h (h2.imp id And.left) x hx
          · exact H (.inl (h.elim (T_lt_trans hv) (· ▸ hv))) x hx
          · exact hx.elim
          · exact ⟨y, .inl ⟨hu, .inr hy⟩, hxy⟩
    · exact hx.elim
| P _ _ (P t0 t1 t2), ha, t => K_P2 (@K_om _ (P t0 t1 t2) ha t)

theorem G_lt {u : Nat} {a b z : T} (hK : K u b a z) (hz : ∀ x, G u x z → x < b)
    (ha : ∀ x, G u x a → x < a) (h : b < a) : ∀ {t}, (∀ x, G u x t → G u x b) → ∀ x, G u x t → x < b
| P _ _ _, ht, x, .inr hx => G_lt hK hz ha h (fun x hx => ht x (.inr hx)) x hx
| P _ _ _, ht, x, .inl ⟨hu, .inr hx⟩ =>
  G_lt hK hz ha h (fun x hx => ht x (.inl ⟨hu, .inr hx⟩)) x hx
| P _ t1 _, ht, _, .inl ⟨hu, .inl rfl⟩ => by
  have hx := ht t1 (.inl ⟨hu, .inl rfl⟩)
  refine (T_lt_total t1 b).elim id fun hb => ?_
  obtain h1 | ⟨y, hy, h1⟩ := hK a (.inl h) (.inr rfl) _ hx
  · exact hz _ h1
  have h2 : t1 < a := h1.elim (T_lt_trans · (ha y hy)) (· ▸ ha y hy)
  obtain h1 | ⟨y, hy, h1⟩ := hK t1 (hb.symm.imp id .symm) (.inl h2) _ hx
  · exact hz _ h1
  · have h3 := G_lt hK hz ha h (fun x hx => ht x (.inl ⟨hu, .inr hx⟩)) y hy
    exact h1.elim (T_lt_trans · h3) (· ▸ h3)

theorem lt_P_self {s0 : Nat} {s1 y : T} : ∀ {x : T}, isNF x → x < P s0 s1 y → x < P s0 s1 x
| Z, _, _ => trivial
| P _ _ _, _, .inl h => .inl h
| P _ _ _, _, .inr ⟨rfl, .inl h⟩ => lt_P1 h
| P _ _ _, hx, .inr ⟨rfl, .inr ⟨rfl, _⟩⟩ => lt_P2 hx.2.2.2

theorem G_index {u m : Nat} {x : T} (hu : m < u) : ∀ {t : T}, index_Prop m t → ¬ G u x t
| Z, _ => id
| P _ _ _, h => fun hx =>
  have h := index_Prop_P.mp h
  hx.elim (fun hx => absurd hx.1 (Nat.not_le_of_lt (Nat.lt_of_le_of_lt h.1 hu))) (G_index hu h.2)

theorem isNF_fund : ∀ {a t : T}, isNF a → (∀ m, dom a = .Om m → isNF t ∧ index_Prop m t) →
    isNF (fund a t)
| Z, _, _, _ => trivial
| P 0 Z Z, _, _, _ => trivial
| P (l + 1) Z Z, _, _, ht => (ht l rfl).1
| P s0 (P t0 t1 t2) Z, t, ha, ht => by
  obtain ⟨h1, -, hG, -⟩ := ha
  have key {u z} (hu : ∀ m, dom (P t0 t1 t2) = .Om m → isNF u ∧ index_Prop m u)
      (hK : K s0 (fund (P t0 t1 t2) u) (P t0 t1 t2) z)
      (hz : ∀ x, G s0 x z → x < fund (P t0 t1 t2) u) : isNF (P s0 (fund (P t0 t1 t2) u) Z) :=
    ⟨isNF_fund h1 hu, trivial, G_lt hK hz hG
      (fundStep_lt ⟨nofun, u, fun m e => (hu m e).2, rfl⟩) fun _ => id, trivial⟩
  have h0 : dom (P t0 t1 t2) ≠ .zero := fun h => nomatch dom_zero h
  generalize P t0 t1 t2 = s1 at *
  cases hd : dom s1 with
  | zero => exact absurd hd h0
  | one =>
    simp only [fund, hd, ite_true]
    have h := key (u := Z) (by simp [hd]) (K_om (by simp [hd]) Z) nofun
    refine (iter_ind (X := fun v => isNF v ∧ ∃ w, v = P s0 (fund s1 Z) w) ⟨h, _, rfl⟩ ?_ t).1
    rintro _ ⟨hv, w, rfl⟩
    exact ⟨⟨h.1, hv, h.2.2.1, lt_P2 hv.2.2.2⟩, _, rfl⟩
  | om =>
    simp only [fund, hd, ite_true]
    exact key (by simp [hd]) (K_om (by simp [hd]) t) nofun
  | Om m =>
    by_cases hm : s0 ≤ m
    · simp only [fund, hd, hm, ite_true]
      refine iter_Om_ind hd (X := fun v => isNF (P s0 v Z)) ⟨trivial, trivial, nofun, trivial⟩
        (fun v hv h => key (fun _ e => ?_) (K_Om hd _) fun x hx => ?_) t
      · cases hd.symm.trans e
        exact ⟨⟨h.1, trivial, fun x hx => h.2.2.1 x (G_mono hm hx), trivial⟩,
          index_Prop_P.mpr ⟨Nat.le_refl m, trivial⟩⟩
      · exact hx.elim (fun hx => hx.2.elim (· ▸ hv) fun hx => T_lt_trans (h.2.2.1 x hx) hv)
          False.elim
    · simp only [fund, hd, hm, ite_true, ite_false]
      have ht := ht m (by simp [dom, hd, hm])
      exact key (fun _ e => by cases hd.symm.trans e; exact ht) (K_Om hd t)
        fun _ hx => absurd hx (G_index (Nat.lt_of_not_le hm) ht.2)
| P s0 s1 (P t0 t1 t2), t, ⟨h1, h2, hG, h⟩, ht =>
  have h' := @isNF_fund (P t0 t1 t2) t h2 ht
  ⟨h1, h', hG, lt_P_self h' (T_lt_trans
    (@fundStep_lt _ (P t0 t1 t2) ⟨nofun, t, fun m hm => (ht m hm).2, rfl⟩) h)⟩

theorem index_Prop_lt {m : Nat} : ∀ {x y : T}, isNF x → x < y → index_Prop m y → index_Prop m x
| Z, _, _, _, _ => trivial
| P _ _ _, Z, _, h, _ => absurd h (not_lt_Z _)
| P _ _ _, P _ _ _, hx, h, hy =>
  index_Prop_P.mpr ⟨Nat.le_trans (h.elim Nat.le_of_lt fun h => Nat.le_of_eq h.1)
    (index_Prop_P.mp hy).1, index_Prop_lt hx.2.1 (T_lt_trans hx.2.2.2 h) hy⟩

theorem exists_fundStep {a b : T} (hb : isNF b) (h : b < a) :
    ∃ t, (∀ m, dom a = .Om m → isNF t ∧ index_Prop m t) ∧
      (b < fund a t ∨ dom a = .one ∧ b = fund a t) := by
  cases ha : dom a with
  | zero => exact absurd (dom_zero ha ▸ h) (not_lt_Z b)
  | one => exact ⟨Z, nofun, (dom_one ha h).imp id (⟨rfl, ·⟩)⟩
  | om =>
    have ⟨⟨t, ht⟩, _⟩ := Bach_fund ha hb h
    exact ⟨t, nofun, .inl ht⟩
  | Om m =>
    have ⟨k, hk⟩ : ∃ k, b < fund a (P m (P k Z Z) Z) :=
      (fund_Om ha h).elim (fun H => ⟨0, H _⟩) fun ⟨y, _, H⟩ => match y with
        | Z => ⟨0, (H _).1 trivial⟩
        | P y0 _ _ => ⟨y0 + 1, (H _).1 (.inl (Nat.lt_succ_self _))⟩
    refine ⟨_, fun _ e => ?_, .inl hk⟩
    cases e
    refine ⟨⟨⟨trivial, trivial, nofun, trivial⟩, trivial, fun x hx => ?_, trivial⟩,
      index_Prop_P.mpr ⟨Nat.le_refl m, trivial⟩⟩
    obtain ⟨_, rfl | hx⟩ | hx := hx
    · trivial
    all_goals exact hx.elim

theorem fund_cofinal {m : Nat} {a b : T} (hd : dom a = .Om m) (hb : isNF b) (h : b < a) :
    ∃ t, isNF t ∧ index_Prop m t ∧ b < fund a t :=
  have ⟨t, ht, h⟩ := exists_fundStep hb h
  ⟨t, (ht m hd).1, (ht m hd).2, h.resolve_right fun h => nomatch hd.symm.trans h.1⟩

theorem fund_cont {m : Nat} {a x y : T} (hd : dom a = .Om m) (hx : isNF x) (hy : isNF y)
    (hm : index_Prop m y) (h0 : dom y ≠ .zero) (h1 : dom y ≠ .one) :
    x < fund a y → ∃ z, (isNF z ∧ index_Prop m z ∧ z < y) ∧ x < fund a z := by
  have hZ : y ≠ Z := by rintro rfl; exact h0 rfl
  have hZ' : isNF Z ∧ index_Prop m Z ∧ Z < y :=
    ⟨trivial, trivial, (Z_le y).resolve_right hZ.symm⟩
  refine Om_ind (X := fun _ f => ∀ {x}, isNF x → x < f y →
    ∃ z, (isNF z ∧ index_Prop m z ∧ z < y) ∧ x < f z) ?_ ?_ ?_ hd hx
  · intro x hx h
    have ⟨t, ht, h⟩ := exists_fundStep hx h
    have hz := isNF_fund hy ht
    have hlt := fundStep_lt ⟨hZ, t, fun m e => (ht m e).2, rfl⟩
    exact ⟨_, ⟨hz, index_Prop_lt hz hlt hm, hlt⟩, h.resolve_right fun h => h1 h.1⟩
  · intro s0 s1 f _ ih x hx h
    obtain h | ⟨x1, x2, rfl, h'⟩ := lt_P_Z_cases h
    · exact ⟨Z, hZ', h _ _⟩
    · exact (ih hx.1 h').imp fun _ => .imp id lt_P1
  · intro s0 s1 s2 f ih x hx h
    obtain h | ⟨_, rfl, h'⟩ := lt_P_cases h
    · exact ⟨Z, hZ', h _⟩
    · exact (ih hx.2.1 h').imp fun _ => .imp id lt_P2

open Relation in
theorem transGen_iff {α : Type} (f : α → T) (hf : ∀ a t, (∀ m, dom (f a) = .Om m →
    isNF t ∧ index_Prop m t) → ∃ c, f c = fund (f a) t) {a b : α} (hb : isNF (f b)) :
    f b < f a ↔ TransGen (fun b a => fundStep (f b) (f a)) b a := by
  constructor
  · induction a using (InvImage.wf f fundStep_wellFounded).induction with
    | _ a ih =>
      intro h
      obtain ⟨t, ht, h'⟩ := exists_fundStep hb h
      obtain ⟨c, hc⟩ := hf a t ht
      have ha : fundStep (f c) (f a) :=
        ⟨fun e => not_lt_Z _ (e ▸ h), t, fun m e => (ht m e).2, hc⟩
      rw [← hc] at h'
      obtain h | ⟨-, e⟩ := h'
      · exact (ih c ha h).tail ha
      · exact .single (e ▸ ha)
  · intro h
    induction h with
    | single h => exact fundStep_lt h
    | tail _ h ih => exact T_lt_trans ih (fundStep_lt h)

theorem lt_iff_transGen {a b : T} (hb : isNF b) : b < a ↔ Relation.TransGen fundStep b a :=
  transGen_iff id (fun _ _ _ => ⟨_, rfl⟩) hb

theorem lt_iff_transGen_NF {a b : {t : T // isNF t}} :
    b.1 < a.1 ↔ Relation.TransGen (fun b a : {t : T // isNF t} => fundStep b.1 a.1) b a :=
  transGen_iff Subtype.val (fun a _ ht => ⟨⟨_, isNF_fund a.2 ht⟩, rfl⟩) b.2

theorem wf_NF : WellFounded fun a b : {t : T // isNF t} => a.1 < b.1 :=
  Subrelation.wf (fun {a _} h => (lt_iff_transGen a.2).mp h)
    (InvImage.wf Subtype.val fundStep_wellFounded.transGen)

theorem bachmann {a b t : T} (hb : isNF b) (ha : dom a = .om) (h1 : fund a t < b) (h2 : b < a) :
    fund a t ≤ fund b Z :=
  (Bach_fund ha hb h2).2 t h1 Z

end NF

#print axioms wf_NF
#print axioms T_lt_total
#print axioms lt_iff_transGen
#print axioms bachmann
#print axioms isNF_fund
#print axioms fund_mono
#print axioms fund_om_lt
#print axioms fund_cofinal
#print axioms fund_cont
#print axioms lt_iff_transGen_NF

end Buchholz
