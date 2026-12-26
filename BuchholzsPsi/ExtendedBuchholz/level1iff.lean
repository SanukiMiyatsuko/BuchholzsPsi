import BuchholzsPsi.ExtendedBuchholz.isOT

/-! 書き換えた定義が元の定義と同値なことの証明。`Orig` の中が元の定義そのまま。 -/

namespace ExtendedBuchholz

open T

namespace Orig

section
attribute [-instance] instLTT instLET decLt

def comp : T → T → Ordering
| Z, Z => .eq
| Z, P _ _ _ => .lt
| P _ _ _, Z => .gt
| P s0 s1 s2, P t0 t1 t2 =>
  match comp s0 t0 with
  | .eq =>
    match comp s1 t1 with
    | .eq => comp s2 t2
    | o => o
  | o => o

local instance : Ord T := ⟨comp⟩

local instance oLT : LT T := ltOfOrd

local instance oLE : LE T := leOfOrd

def iter (F : T → T) : T → T
| Z => F Z
| P _ _ s2 => F (iter F s2)

mutual
def dom (s : T) : Cof :=
  match s with
  | Z => .zero
  | P s0 s1 s2 =>
    if s2 = Z then
      match dom s1 with
      | .zero =>
        match dom s0 with
        | .zero => .one
        | .one => .Om (fund s0 Z)
        | d => d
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
      match _h1 : dom s1 with
      | .zero =>
        match dom s0 with
        | .zero => Z
        | .one => t
        | _ => P (fund s0 t) Z Z
      | .one => iter (P s0 (fund s1 Z) ·) t
      | .om => P s0 (fund s1 t) Z
      | .Om l =>
        if s0 ≤ l then
          let F x := fund s1 (P l x Z)
          P s0 (iter F t) Z
        else P s0 (fund s1 t) Z
    else P s0 s1 (fund s2 t)
end

def Lim : Nat → T
| 0 => Z
| n + 1 => P (Lim n) Z Z

inductive isOT : T → Prop where
| base (n : Nat) : isOT (P Z (Lim n) Z)
| step (s t : T) (h : isOT s) : isOT (fund s t)

inductive isSubT : T → T → Prop where
| refl (s : T) : isSubT s s
| sub {s : T} {a b c : T} : isSubT s a → isSubT s (P a b c)
| arg {s : T} {a b c : T} : isSubT s b → isSubT s (P a b c)
| tail {s : T} {a b c : T} : isSubT s c → isSubT s (P a b c)

def isSubOT (s : T) : Prop := ∃ y : T, isOT y ∧ isSubT s y

def head : T → T
| Z => Z
| P s0 s1 _ => P s0 s1 Z

def G (u : T) : T → List T
| Z => []
| P s0 s1 s2 =>
  G u s2 ++
  if u ≤ s0 then
    [s1] ++ G u s0 ++ G u s1
  else []

inductive isNF : T → Prop where
| z : isNF Z
| p (s0 s1 s2 : T) (hs0 : isNF s0) (hs1 : isNF s1) (hs2 : isNF s2)
  (h1 : ∀ x : T, x ∈ G s0 s1 → x < s1)
  (h2 : head s2 ≤ P s0 s1 Z) :
  isNF (P s0 s1 s2)

end

theorem comp_eq : ∀ {s t : T}, comp s t = .eq ↔ s = t
| Z, Z => by simp [comp]
| Z, P _ _ _ => by simp [comp]
| P _ _ _, Z => by simp [comp]
| P s0 s1 s2, P t0 t1 t2 => by
  rw [comp, T.P.injEq, ← @comp_eq s0, ← @comp_eq s1, ← @comp_eq s2]
  cases comp s0 t0 <;> cases comp s1 t1 <;> simp

theorem lt_iff : ∀ {s t : T}, oLT.lt s t ↔ s < t
| Z, Z => ⟨nofun, fun h => (not_lt_Z _ h).elim⟩
| Z, P _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
| P _ _ _, Z => ⟨nofun, fun h => (not_lt_Z _ h).elim⟩
| P s0 s1 s2, P t0 t1 t2 => by
  rw [lt_P, ← @lt_iff s0, ← @lt_iff s1, ← @lt_iff s2]
  change comp _ _ = .lt ↔ comp _ _ = .lt ∨ _ ∧ (comp _ _ = .lt ∨ _ ∧ comp _ _ = .lt)
  rw [comp, ← comp_eq, ← comp_eq]
  cases comp s0 t0 <;> cases comp s1 t1 <;> simp

theorem le_iff {s t : T} : oLE.le s t ↔ s ≤ t := by
  change (comp s t).isLE ↔ s < t ∨ _
  rw [← lt_iff, ← comp_eq]
  change _ ↔ comp s t = .lt ∨ _
  cases comp s t <;> simp

theorem not_lt {s t : T} : ¬ s < t ↔ t ≤ s :=
  ⟨(total s t).resolve_left, fun h h' => absurd_le h' h⟩

theorem iter_eq (F : T → T) : ∀ t, iter F t = ExtendedBuchholz.iter F t
| Z => rfl
| P _ _ t => congrArg F (iter_eq F t)

theorem df_eq : ∀ s : T, dom s = (df s).1 ∧ fund s = (df s).2
| Z => by constructor; simp [dom, df]; funext t; simp [fund, df]
| P s0 s1 Z => by
  have ⟨h1, h2⟩ := df_eq s0
  have ⟨h3, h4⟩ := df_eq s1
  have hd : dom (P s0 s1 Z) = (df (P s0 s1 Z)).1 := by
    rw [dom, df]
    simp only [ite_true, h1, h2, h3]
    rcases df s1 with ⟨_ | _ | _ | l, f⟩
    · rcases df s0 with ⟨_ | _ | _ | _, f⟩ <;> rfl
    · rfl
    · rfl
    · by_cases h : l < s0
      · simp [h, le_iff, ← not_lt]
      · simp [h, le_iff, ← not_lt]
  refine ⟨hd, funext fun t => ?_⟩
  rw [fund, df]
  simp only [ite_true, h1, h2, h4, iter_eq]
  split <;> rename_i h <;> rw [h3] at h <;> revert h <;>
    rcases df s1 with ⟨_ | _ | _ | l, f⟩ <;> intro h <;> cases h
  · rcases df s0 with ⟨_ | _ | _ | _, f⟩ <;> rfl
  · rfl
  · rfl
  · rename_i l
    by_cases h : l < s0
    · simp [h, le_iff, ← not_lt]
    · simp [h, le_iff, ← not_lt]
| P s0 s1 (P t0 t1 t2) => by
  have ⟨h1, h2⟩ := df_eq (P t0 t1 t2)
  constructor
  · rw [dom]; simp [h1, df]
  · funext t; rw [fund]; simp [h2, df]

theorem dom_eq : dom = ExtendedBuchholz.dom := funext fun s => (df_eq s).1

theorem fund_eq : fund = ExtendedBuchholz.fund := funext fun s => (df_eq s).2

theorem Lim_eq : ∀ n, Lim n = ExtendedBuchholz.Lim n
| 0 => rfl
| n + 1 => congrArg (P · Z Z) (Lim_eq n)

theorem isOT_iff {s : T} : isOT s ↔ ExtendedBuchholz.isOT s := by
  constructor <;> intro h <;> induction h
  · rw [Lim_eq]; exact .base _
  · rw [fund_eq]; exact .step _ _ ‹_›
  · rw [← Lim_eq]; exact .base _
  · rw [← fund_eq]; exact .step _ _ ‹_›

theorem isSubT_iff {s t : T} : isSubT s t ↔ ExtendedBuchholz.isSubT s t := by
  constructor <;> intro h <;> induction h
  · exact .refl
  · exact .sub ‹_›
  · exact .arg ‹_›
  · exact .tail ‹_›
  · exact .refl _
  · exact .sub ‹_›
  · exact .arg ‹_›
  · exact .tail ‹_›

theorem isSubOT_iff {s : T} : isSubOT s ↔ ExtendedBuchholz.isSubOT s :=
  exists_congr fun _ => and_congr isOT_iff isSubT_iff

theorem B_iff {u : T} {S : T → Prop} : ∀ {t : T}, B u S t ↔ ∀ x ∈ G u t, S x
| Z => by simp [G, B]
| P s0 s1 s2 => by
  simp only [G, B, @B_iff u S s0, @B_iff u S s1, @B_iff u S s2, List.mem_append]
  by_cases h : oLE.le u s0
  · have h' := le_iff.mp h
    simp [h, h', or_imp, forall_and]
  · have h' := fun k => h (le_iff.mpr k)
    simp only [h, ite_false, List.not_mem_nil, or_false]
    exact ⟨And.left, fun h => ⟨h, fun k => (h' k).elim⟩⟩

theorem head_iff {s0 s1 s2 : T} (h : ExtendedBuchholz.isNF s2) :
    oLE.le (head s2) (P s0 s1 Z) ↔ s2 < P s0 s1 s2 := by
  rw [le_iff]
  cases s2 with
  | Z => exact ⟨fun _ => trivial, fun _ => Z_le _⟩
  | P a b c =>
    have hc := h.2.2.2.2
    rw [head, le_P, lt_P]
    constructor
    · rintro (h | ⟨rfl, h | ⟨rfl, _⟩⟩)
      · exact .inl h
      · exact .inr ⟨rfl, .inl h⟩
      · exact .inr ⟨rfl, .inr ⟨rfl, hc⟩⟩
    · exact .imp id (.imp id (.imp id fun h => ⟨h.1, .inr rfl⟩))

theorem isNF_iff : ∀ {t : T}, isNF t ↔ ExtendedBuchholz.isNF t
| Z => ⟨fun _ => trivial, fun _ => .z⟩
| P s0 s1 s2 => by
  constructor
  · intro h
    cases h with
    | p _ _ _ h0 h1 h2 hG hh =>
      have h2 := isNF_iff.mp h2
      exact ⟨isNF_iff.mp h0, isNF_iff.mp h1, h2, B_iff.mpr fun x hx => lt_iff.mp (hG x hx),
        (head_iff h2).mp hh⟩
  · intro ⟨h0, h1, h2, hG, hh⟩
    exact .p _ _ _ (isNF_iff.mpr h0) (isNF_iff.mpr h1) (isNF_iff.mpr h2)
      (fun x hx => lt_iff.mpr (B_iff.mp hG x hx)) ((head_iff h2).mpr hh)

/-- 元の定義での `wf_NF`。 -/
theorem wf_NF : WellFounded (fun a b : {t : T // isNF t} => oLT.lt a.1 b.1) := by
  refine Subrelation.wf ?_
    (InvImage.wf (fun a : {t : T // isNF t} => ⟨a.1, isNF_iff.mp a.2⟩) ExtendedBuchholz.wf_NF)
  exact fun h => lt_iff.mp h

/-- 元の定義での `isSubOT_iff_isNF`。 -/
theorem isSubOT_iff_isNF (s : T) : isSubOT s ↔ isNF s :=
  isSubOT_iff.trans ((ExtendedBuchholz.isSubOT_iff_isNF s).trans isNF_iff.symm)

end Orig

#print axioms Orig.dom_eq
#print axioms Orig.fund_eq
#print axioms Orig.wf_NF
#print axioms Orig.isSubOT_iff_isNF

end ExtendedBuchholz
