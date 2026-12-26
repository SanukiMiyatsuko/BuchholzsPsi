/-! Buchholz の ψ の表記系の項と基本列の定義、基本列の整礎性。

`dom`・`fund` と証明（`isW`・`A_v`・`W_star`）は
W. Buchholz, An independence result for (Π¹₁-CA)+BI (1987) の 2 節による。
ただし添字は自然数だけとし、`dom s1 = .Om l` で `s0 ≤ l` のときの `fund` は、共終になるよう反復に替えた。 -/

namespace Buchholz

inductive T where
| Z
| P (s0 : Nat) (s1 s2 : T)
deriving DecidableEq

open T

def iter (F : T → T) : T → T
| Z => F Z
| P _ _ s2 => F (iter F s2)

inductive Cof where
| zero
| one
| om
| Om (l : Nat)
deriving DecidableEq

def dom : T → Cof
| Z => .zero
| P s0 s1 s2 =>
  if s2 = Z then
    match dom s1 with
    | .zero =>
      match s0 with
      | 0 => .one
      | l + 1 => .Om l
    | .Om l =>
      if s0 ≤ l then .om
      else .Om l
    | _ => .om
  else dom s2

def fund (s t : T) : T :=
  match s with
  | Z => Z
  | P s0 s1 s2 =>
    if s2 = Z then
      match dom s1 with
      | .zero =>
        match s0 with
        | 0 => Z
        | _ + 1 => t
      | .one => iter (P s0 (fund s1 Z) ·) t
      | .om => P s0 (fund s1 t) Z
      | .Om l =>
        if s0 ≤ l then
          let F x := fund s1 (P l x Z)
          P s0 (iter F t) Z
        else P s0 (fund s1 t) Z
    else P s0 s1 (fund s2 t)

def index_Prop (n : Nat) : T → Prop
| Z => True
| P s0 _ s2 =>
  if s0 ≤ n then
    index_Prop n s2
  else
    False

def isW : Nat → T → Prop
| u, a =>
  ∀ X : T → Prop,
    (∀ b : T, index_Prop u b →
      (b = Z
      ∨ ((dom b = .one ∨ dom b = .om) ∧ ∀ t : T, X (fund b t))
      ∨ (∃ m, ∃ _ : m < u, ∃ _ : dom b = .Om m,
          ∀ z : T, index_Prop m z → isW m z → X (fund b z)))
      → X b)
    → X a

def A_v (v : Nat) (X : T → Prop) (a : T) : Prop :=
  index_Prop v a ∧
    (a = Z
    ∨ ((dom a = .one ∨ dom a = .om) ∧ ∀ t : T, X (fund a t))
    ∨ (∃ m, ∃ _ : m < v, ∃ _ : dom a = .Om m,
        ∀ z : T, index_Prop m z → isW m z → X (fund a z)))

def W_star (v : Nat) (a : T) : Prop :=
  ∀ u < v, isW u (P u a Z)

def fundStep (b a : T) : Prop :=
  a ≠ Z ∧ ∃ t : T, (∀ m, dom a = .Om m → index_Prop m t) ∧ b = fund a t

theorem index_Prop_P {v s0 : Nat} {s1 s2 : T} :
    index_Prop v (P s0 s1 s2) ↔ s0 ≤ v ∧ index_Prop v s2 := by
  rw [index_Prop]
  split <;> simp [*]

theorem index_Prop_mono {u v : Nat} (h : u ≤ v) : ∀ {a : T}, index_Prop u a → index_Prop v a
| Z, _ => trivial
| P _ _ _, ha =>
  have ha := index_Prop_P.mp ha
  index_Prop_P.mpr ⟨Nat.le_trans ha.1 h, index_Prop_mono h ha.2⟩

theorem exists_index_Prop : ∀ a : T, ∃ v, index_Prop v a
| Z => ⟨0, trivial⟩
| P s0 _ s2 =>
  have ⟨v, h⟩ := exists_index_Prop s2
  ⟨s0 + v, index_Prop_P.mpr ⟨Nat.le_add_right .., index_Prop_mono (Nat.le_add_left ..) h⟩⟩

theorem iter_ind {X : T → Prop} {F : T → T} (h0 : X (F Z)) (h : ∀ x, X x → X (F x)) :
    ∀ t, X (iter F t)
| Z => h0
| P _ _ s2 => h _ (iter_ind h0 h s2)

theorem dom_P {s0 : Nat} {s1 s2 : T} (h : s2 ≠ Z) : dom (P s0 s1 s2) = dom s2 := by
  simp [dom, h]

theorem fund_P {s0 : Nat} {s1 s2 : T} (h : s2 ≠ Z) (t : T) :
    fund (P s0 s1 s2) t = P s0 s1 (fund s2 t) := by
  simp [fund, h]

theorem A_v_mono {u v : Nat} {X Y : T → Prop} (h : u ≤ v) (hXY : ∀ a, X a → Y a) {a : T} :
    A_v u X a → A_v v Y a
| ⟨hi, ha⟩ => ⟨index_Prop_mono h hi, ha.imp id (.imp (.imp id fun hf t => hXY _ (hf t))
    fun ⟨m, hm, hd, hf⟩ => ⟨m, Nat.lt_of_lt_of_le hm h, hd, fun z hz hw => hXY _ (hf z hz hw)⟩)⟩

theorem isW_ind {v : Nat} {X : T → Prop} (hX : ∀ a, A_v v X a → X a) {a : T} (ha : isW v a) :
    X a := by
  rw [isW] at ha
  exact ha X fun b hi hb => hX b ⟨hi, hb⟩

theorem isW_of_A_v {v : Nat} {a : T} (ha : A_v v (isW v) a) : isW v a := by
  rw [isW]
  intro X hX
  have ⟨hi, ha⟩ := A_v_mono (Nat.le_refl v) (fun _ => isW_ind fun b hb => hX b hb.1 hb.2) ha
  exact hX a hi ha

theorem isW_mono {u v : Nat} (h : u ≤ v) {a : T} : isW u a → isW v a :=
  isW_ind fun _ ha => isW_of_A_v (A_v_mono h (fun _ => id) ha)

theorem isW_P {v s0 : Nat} {s1 s2 : T} (h1 : isW v (P s0 s1 Z)) (h0 : s0 ≤ v) :
    isW v s2 → isW v (P s0 s1 s2) :=
  isW_ind (X := fun x => isW v (P s0 s1 x)) fun a ⟨hi, ha⟩ => by
    by_cases h : a = Z
    · rwa [h]
    · refine isW_of_A_v ⟨index_Prop_P.mpr ⟨h0, hi⟩, .inr ?_⟩
      simp only [dom_P h, fund_P h]
      exact ha.resolve_left h

theorem W_star_Z (v : Nat) : W_star v Z := by
  intro u _
  refine isW_of_A_v ⟨index_Prop_P.mpr ⟨Nat.le_refl u, trivial⟩, .inr ?_⟩
  cases u with
  | zero => exact .inl ⟨.inl rfl, fun _ => isW_of_A_v ⟨trivial, .inl rfl⟩⟩
  | succ l => exact .inr ⟨l, Nat.lt_succ_self l, rfl, fun _ _ => isW_mono (Nat.le_succ l)⟩

theorem W_star_closed {v : Nat} (a : T) (h : A_v v (W_star v) a) : W_star v a := by
  obtain ⟨-, rfl | ⟨hd | hd, hf⟩ | ⟨m, hm, hd, hf⟩⟩ := h
  · exact W_star_Z v
  all_goals
    intro u hu
    refine isW_of_A_v ⟨index_Prop_P.mpr ⟨Nat.le_refl u, trivial⟩, .inr ?_⟩
  · refine .inl ⟨.inr (by simp [dom, hd]), fun t => ?_⟩
    simp only [fund, hd, ite_true]
    have h := hf Z u hu
    exact iter_ind h (fun _ => isW_P h (Nat.le_refl u)) t
  · refine .inl ⟨.inr (by simp [dom, hd]), fun t => ?_⟩
    simp only [fund, hd, ite_true]
    exact hf t u hu
  · by_cases hle : u ≤ m
    · refine .inl ⟨.inr (by simp [dom, hd, hle]), fun t => ?_⟩
      simp only [fund, hd, hle, ite_true]
      have hF (x : T) (hx : W_star v x) : W_star v (fund a (P m x Z)) :=
        hf _ (index_Prop_P.mpr ⟨Nat.le_refl m, trivial⟩) (hx m hm)
      exact iter_ind (hF Z (W_star_Z v)) hF t u hu
    · refine .inr ⟨m, Nat.lt_of_not_le hle, by simp [dom, hd, hle], fun z hz hw => ?_⟩
      simp only [fund, hd, hle, ite_true, ite_false]
      exact hf z hz hw u hu

theorem isW_of_index_Prop : ∀ {a : T} {v : Nat}, index_Prop v a → isW v a
| Z, _, _ => isW_of_A_v ⟨trivial, .inl rfl⟩
| P s0 s1 s2, v, h => by
  have ⟨h0, h2⟩ := index_Prop_P.mp h
  have ⟨u, h1⟩ := exists_index_Prop s1
  have h1 : isW (s0 + 1 + u) s1 := isW_mono (Nat.le_add_left ..) (isW_of_index_Prop h1)
  have h1 : isW s0 (P s0 s1 Z) := isW_ind W_star_closed h1 s0 (Nat.le_add_right ..)
  exact isW_P (isW_mono h0 h1) h0 (isW_of_index_Prop h2)

theorem fundStep_wellFounded : WellFounded fundStep := by
  refine ⟨fun a => ?_⟩
  have ⟨v, hv⟩ := exists_index_Prop a
  refine isW_ind (fun a ⟨_, ha⟩ => ⟨a, ?_⟩) (isW_of_index_Prop hv)
  rintro _ ⟨hZ, t, ht, rfl⟩
  obtain rfl | ⟨_, hf⟩ | ⟨m, _, hd, hf⟩ := ha
  · exact absurd rfl hZ
  · exact hf t
  · exact hf t (ht m hd) (isW_of_index_Prop (ht m hd))

#print axioms fundStep_wellFounded

end Buchholz
