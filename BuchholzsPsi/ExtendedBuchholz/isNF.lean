import BuchholzsPsi.ExtendedBuchholz.WellFounded

/-! `dom` と `fund` の定義と、標準形の上での狭義減少・共終性・標準形で閉じること。 -/

open T

inductive Cof where
| zero
| one
| om
| Om (l : T)

def iter (F : T → T) : T → T
| Z => F Z
| P _ _ s2 => F (iter F s2)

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

namespace T

theorem B_of_lt {u : T} {S : T → Prop} : ∀ {t : T}, isNF t → t < u → B u S t
| Z, _, _ => trivial
| P a b c, h, h' => ⟨B_of_lt h.2.2.1 (trans h.2.2.2.2 h'),
  fun k => absurd_le (trans (s0_lt a b c) h') k⟩

theorem B_self {u s t : T} (h : B u (· < s) t)
    (H : ∀ e, t ≤ e → e ≤ s → B u (· < t) e → B u (· < t) t) : B u (· < t) t := by
  have key w : B u (· < s) w → (B u (· < t) w → B u (· < t) t) → B u (· < t) t := by
    induction w with
    | Z => exact fun _ k => k trivial
    | P a b c ha hb hc =>
      exact fun ⟨h1, h2⟩ K => hc h1 fun h1 => (total a u).elim
        (fun k => K ⟨h1, absurd_le k⟩) fun k =>
          have ⟨h2, h3, h4⟩ := h2 k
          ha h3 fun h3 => hb h4 fun h4 =>
            (total b t).elim (K ⟨h1, fun _ => ⟨·, h3, h4⟩⟩) (H b · (.inl h2) h4)
  exact key t h id

/-- `s` の形ごとの、`dom s = d` と `fund s`。`d = .Om l` のときは `g v = fund s (P l v Z)`。 -/
inductive Sh : T → Cof → (T → T) → Prop where
| one : Sh (P Z Z Z) .one fun _ => Z
| Om {a g} : Sh a .one g → Sh (P a Z Z) (.Om (g Z)) fun v => P (g Z) v Z
| succ {a b g} : Sh b .one g → Sh (P a b Z) .om (iter (P a (g Z)))
| lim {a b l g} : Sh b (.Om l) g → a ≤ l → Sh (P a b Z) .om fun v => P a (iter g v) Z
| c0 {a d g} : d ≠ .one → Sh a d g → Sh (P a Z Z) d fun v => P (g v) Z Z
| c1 {a b d g} : d ≠ .one → (∀ l, d = .Om l → l < a) → Sh b d g →
    Sh (P a b Z) d fun v => P a (g v) Z
| c2 {a b c d g} : Sh c d g → Sh (P a b c) d fun v => P a b (g v)

def arg (v : T) : Cof → T
| .Om l => P l v Z
| _ => v

theorem Sh.ne_zero {s : T} {d : Cof} {g : T → T} (h : Sh s d g) : d ≠ .zero := by
  induction h <;> first | assumption | nofun

theorem sh : ∀ s, s ≠ Z → Sh s (dom s) fun v => fund s (arg v (dom s))
| Z, h => absurd rfl h
| P _ _ (P _ _ _), _ => .c2 (sh (P _ _ _) nofun)
| P Z Z Z, _ => .one
| P (P x y z) Z Z, _ => by
  have h := sh (P x y z) nofun
  simp only [dom, fund, df] at h ⊢
  generalize df (P x y z) = p at h ⊢
  obtain ⟨_ | _ | _ | _, f⟩ := p
  · exact absurd rfl h.ne_zero
  · exact .Om h
  all_goals exact .c0 nofun h
| P a (P x y z) Z, _ => by
  have h := sh (P x y z) nofun
  simp only [dom, fund, df] at h ⊢
  generalize df (P x y z) = p at h ⊢
  obtain ⟨_ | _ | _ | l, f⟩ := p
  · exact absurd rfl h.ne_zero
  · exact .succ h
  · exact .c1 nofun nofun h
  · by_cases k : l < a <;> simp only [k, ite_true, ite_false]
    · exact .c1 nofun (fun | _, rfl => k) h
    · exact .lim h ((total _ _).resolve_left k)

theorem Sh.lt {s : T} {d : Cof} {g : T → T} (h : Sh s d g) (v : T) : g v < s := by
  induction h generalizing v with
  | one => trivial
  | Om _ ih | c0 _ _ ih => exact .inl (ih _)
  | succ _ ih | lim _ _ ih => cases v <;> exact lt_P1 (ih _)
  | c1 _ _ _ ih => exact lt_P1 (ih v)
  | c2 _ ih => exact lt_P2 (ih v)

/-- 共終性: `x < s` は基本列 `g` に追い越される。`d = .Om l` では `G l x` の元 `y` 一つで決まる。 -/
def cof (g : T → T) (x : T) : Cof → Prop
| .zero => True
| .one => x ≤ g Z
| .om => ∃ v, x < g v
| .Om l => (∀ v, x < g v) ∨ ∃ y, (∀ S, B l S x → S y) ∧ ∀ v, y < v → x < g v

theorem cof_of_lt {g : T → T} {x : T} {d : Cof} (h : ∀ v, x < g v) : cof g x d :=
  match d with
  | .zero => trivial
  | .one => .inl (h Z)
  | .om => ⟨Z, h Z⟩
  | .Om _ => .inl h

theorem cof_ctx {d : Cof} {g h : T → T} {x x' : T} (H : ∀ v, x' < g v → x < h v)
    (H1 : d = .one → x' = g Z → x = h Z) (HB : ∀ l S, d = .Om l → B l S x → B l S x')
    (hg : cof g x' d) : cof h x d :=
  match d with
  | .zero => trivial
  | .one => hg.imp (H Z) (H1 rfl)
  | .om => Exists.imp H hg
  | .Om l => hg.imp (fun h v => H v (h v)) fun ⟨y, hy, h⟩ =>
      ⟨y, fun S hS => hy S (HB l S rfl hS), fun v hv => H v (h v hv)⟩

theorem Sh.cof {s : T} {d : Cof} {g : T → T} (h : Sh s d g) :
    ∀ x, isNF x → x < s → cof g x d := by
  induction h with
  | one => exact fun
    | Z, _, _ => .inr rfl
    | P _ _ _, _, h => by simp [lt_P, not_lt_Z] at h
  | Om _ ih => exact fun
    | Z, _, _ => .inl fun _ => trivial
    | P x0 x1 _, hx, .inl h => (ih x0 hx.1 h).imp (fun h _ => .inl h) fun e =>
      ⟨x1, fun _ hS => (hS.2 (.inr e.symm)).1, fun _ hv => .inr ⟨e, .inl hv⟩⟩
    | P _ _ _, _, .inr ⟨_, h⟩ => (h.elim (not_lt_Z _) fun h => not_lt_Z _ h.2).elim
  | succ _ ih =>
    intro x hx h
    induction x with
    | Z => exact ⟨Z, trivial⟩
    | P x0 x1 x2 _ _ ih2 =>
      obtain h' | ⟨rfl, h' | ⟨_, h'⟩⟩ := id h
      · exact ⟨Z, .inl h'⟩
      · obtain h' | rfl := ih _ hx.2.1 h'
        · exact ⟨Z, lt_P1 h'⟩
        · exact (ih2 hx.2.2.1 (trans hx.2.2.2.2 h)).elim fun v hv => ⟨P Z Z v, lt_P2 hv⟩
      · exact absurd h' (not_lt_Z _)
  | @lim a b l g _ hl ih =>
    have up w (hw : isNF w) (h : w < b) (hB : B a (fun y => ∃ t, y < iter g t) w) :
        ∃ t, w < iter g t := (ih w hw h).elim (⟨Z, · Z⟩) fun ⟨_, hy, H⟩ =>
      have ⟨t, ht⟩ := hy _ (B_mono (fun _ => id) hB hl)
      ⟨P Z Z t, H _ ht⟩
    have key w : isNF w → B a (· < b) w → B a (fun y => ∃ t, y < iter g t) w := by
      induction w with
      | Z => exact fun _ _ => trivial
      | P d e f hd he hf => exact fun hN hB => ⟨hf hN.2.2.1 hB.1, fun k =>
          have ⟨h1, h2, h3⟩ := hB.2 k
          have h3 := he hN.2.1 h3
          ⟨up e hN.2.1 h1 h3, hd hN.1 h2, h3⟩⟩
    exact fun
    | Z, _, _ => ⟨Z, trivial⟩
    | P _ _ _, _, .inl h => ⟨Z, .inl h⟩
    | P _ x1 _, hx, .inr ⟨rfl, .inl h⟩ =>
      have ⟨t, ht⟩ := up x1 hx.2.1 h (key x1 hx.2.1 (B_mono (fun _ k => trans k h) hx.2.2.2.1))
      ⟨t, lt_P1 ht⟩
    | P _ _ _, _, .inr ⟨_, .inr ⟨_, h⟩⟩ => (not_lt_Z _ h).elim
  | c0 h1 _ ih => exact fun
    | Z, _, _ => cof_of_lt fun _ => trivial
    | P x0 _ _, hx, .inl h => cof_ctx (fun _ => .inl) (absurd · h1) (fun l v _ hB =>
      (total x0 l).elim (B_of_lt hx.1) fun h => (hB.2 h).2.1) (ih x0 hx.1 h)
    | P _ _ _, _, .inr ⟨_, h⟩ => (h.elim (not_lt_Z _) fun h => not_lt_Z _ h.2).elim
  | c1 h1 hl _ ih => exact fun
    | Z, _, _ => cof_of_lt fun _ => trivial
    | P _ _ _, _, .inl h => cof_of_lt fun _ => .inl h
    | P _ x1 _, hx, .inr ⟨rfl, .inl h⟩ => cof_ctx (fun _ => lt_P1) (absurd · h1)
      (fun l v e hB => (hB.2 (.inl (hl l e))).2.2) (ih x1 hx.2.1 h)
    | P _ _ _, _, .inr ⟨_, .inr ⟨_, h⟩⟩ => (not_lt_Z _ h).elim
  | c2 _ ih => exact fun
    | Z, _, _ => cof_of_lt fun _ => trivial
    | P _ _ _, _, .inl h => cof_of_lt fun _ => .inl h
    | P _ _ _, _, .inr ⟨rfl, .inl h⟩ => cof_of_lt fun _ => lt_P1 h
    | P _ _ x2, hx, .inr ⟨rfl, .inr ⟨rfl, h⟩⟩ => cof_ctx (fun _ => lt_P2)
      (fun _ => congrArg _) (fun _ _ _ hB => hB.1) (ih x2 hx.2.2.1 h)

theorem lt_self {a b c c' : T} (h : isNF c) (hc : c < P a b c') : c < P a b c := by
  cases c with
  | Z => trivial
  | P => rw [lt_P] at *; obtain hc | ⟨rfl, hc | ⟨rfl, _⟩⟩ := hc <;> simp [*, h.2.2.2.2]

theorem le_P {a b c a' b' c' : T} :
    P a b c ≤ P a' b' c' ↔ a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c ≤ c') := by
  simp only [LE.le, lt_P, T.P.injEq, or_assoc, ← and_or_left]

theorem btw0 {a b c a' b' c' : T} : ∀ {e : T}, P a b c ≤ e → e ≤ P a' b' c' →
    ∃ e0 e1 e2, e = P e0 e1 e2 ∧ a ≤ e0 ∧ e0 ≤ a'
| Z, h, _ => (h.elim id nofun).elim
| P e0 e1 e2, h, h' =>
  ⟨e0, e1, e2, rfl, (le_P.1 h).imp id And.left, (le_P.1 h').imp id And.left⟩

theorem btw1 {a x w y z : T} : ∀ {e : T}, P a x w ≤ e → e ≤ P a y z →
    ∃ e1 e2, e = P a e1 e2 ∧ (x < e1 ∨ x = e1 ∧ w ≤ e2) ∧ (e1 < y ∨ e1 = y ∧ e2 ≤ z)
| Z, h, _ => (h.elim id nofun).elim
| P e0 e1 e2, h, h' => by
  rw [le_P] at h h'
  obtain h | ⟨rfl, h⟩ := h
  · exact absurd_le h (h'.imp id And.left)
  · exact ⟨e1, e2, rfl, h, (h'.resolve_left (irrefl _)).2⟩

theorem btw_P1 {u y a b c b' c' e : T} (h : P a b c ≤ e) (h' : e ≤ P a b' c')
    (hB : B u (· < y) e) : ∃ e1, b ≤ e1 ∧ e1 ≤ b' ∧
      ((e1 < y → B u (· < y) e1 → B u (· < y) b) → B u (· < y) (P a b Z)) := by
  obtain ⟨e1, e2, rfl, h, h'⟩ := btw1 h h'
  have h := h.imp id And.left
  exact ⟨e1, h, h'.imp id And.left, fun H => ⟨trivial, fun k =>
    have ⟨h1, h2, h3⟩ := hB.2 k
    ⟨le_lt h h1, h2, H h1 h3⟩⟩⟩

/-- `g v` は標準形で、`g v ≤ e ≤ s` のとき `G u (g v)` の元は `G u e` と `v` で抑えられる。 -/
def Nice (s : T) (d : Cof) (g : T → T) (v : T) : Prop :=
  isNF (g v) ∧ ∀ u y e, (∀ l, d = .Om l → u ≤ l → v < y ∧ B u (· < y) v) →
    g v ≤ e → e ≤ s → B u (· < y) e → B u (· < y) (g v)

theorem Nice.P1 {a b v : T} {d : Cof} {g : T → T} (hs : Sh b d g) (hN : isNF (P a b Z))
    (hv : ∀ l, d = .Om l → a ≤ l → v < g v ∧ B a (· < v) v) (h : Nice b d g v) :
    isNF (P a (g v) Z) := by
  have H {y} (hy : g v ≤ y) l e k : v < y ∧ B a (· < y) v :=
    have ⟨h1, h2⟩ := hv l e k
    ⟨lt_le h1 hy, B_mono (fun _ h => trans h (lt_le h1 hy)) h2⟩
  have hb : g v ≤ b := .inl (hs.lt v)
  exact ⟨hN.1, h.1, trivial, B_self (h.2 a b b (H hb) hb (.inr rfl) hN.2.2.2.1)
    fun e => h.2 a (g v) e (H (.inr rfl)), trivial⟩

theorem iter_ind {X : T → Prop} {F : T → T} (h0 : X (F Z)) (h : ∀ x, X x → X (F x)) :
    ∀ t, X (iter F t)
| Z => h0
| P _ _ t => h _ (iter_ind h0 h t)

theorem Sh.nice {s : T} {d : Cof} {g : T → T} (h : Sh s d g) : isNF s → ∀ v,
    (∀ l, d = .Om l → isNF v ∧ B l (· < v) v) → Nice s d g v := by
  induction h with
  | one => exact fun _ _ _ => ⟨trivial, fun _ _ _ _ _ _ _ => trivial⟩
  | Om _ ih =>
    intro hN v hv
    have ⟨h1, h2⟩ := ih hN.1 Z nofun
    have ⟨h3, h4⟩ := hv _ rfl
    refine ⟨⟨h1, h3, trivial, h4, trivial⟩, fun u y e H he he' hB => ?_⟩
    obtain ⟨e0, _, _, rfl, he, he'⟩ := btw0 he he'
    exact ⟨trivial, fun k => have ⟨h5, h6⟩ := H _ rfl k
      ⟨h5, h2 u y e0 nofun he he' (hB.2 (le_le k he)).2.1, h6⟩⟩
  | @succ a b g hs ih =>
    intro hN v _
    have h := ih hN.2.1 Z nofun
    have hP := h.P1 hs hN nofun
    let X x := ∃ w, x = P a (g Z) w ∧ isNF x ∧ ∀ u S, B u S (P a (g Z) Z) → B u S x
    have ⟨w, hw, hw', H⟩ := iter_ind (X := X) ⟨_, rfl, hP, fun _ _ => id⟩ (by
      rintro _ ⟨w, rfl, hw, H⟩
      exact ⟨_, rfl, ⟨hP.1, hP.2.1, hw, hP.2.2.2.1, lt_P2 hw.2.2.2.2⟩,
        fun u S h => ⟨H u S h, h.2⟩⟩) v
    refine ⟨hw', fun u y e _ he he' hB => H u _ ?_⟩
    have ⟨e1, h1, h2, K⟩ := btw_P1 (hw ▸ he) he' hB
    exact K fun _ => h.2 u y e1 nofun h1 h2
  | @lim a b l g hs hl ih =>
    intro hN v _
    let X w := (isNF (P a w Z) ∧ w < b) ∧
      ∀ u y e, w ≤ e → e ≤ b → e < y → B u (· < y) e → B u (· < y) w
    have step w : X w → X (g w) := fun ⟨⟨⟨h0, h1, _, h2, _⟩, h3⟩, h4⟩ =>
      have h2' := B_mono (fun _ => id) h2 hl
      have h5 := (hs.cof w h1 h3).elim (· w) fun ⟨_, hy, H⟩ => H w (hy _ h2')
      have h := ih hN.2.1 w fun | _, rfl => ⟨h1, h2'⟩
      ⟨⟨h.P1 hs hN fun | _, rfl, _ => ⟨h5, h2⟩, hs.lt w⟩, fun u y e k1 k2 k3 k4 =>
        have h6 := lt_le h5 k1
        h.2 u y e (fun | _, rfl, _ => ⟨trans h6 k3, h4 u y e (.inl h6) k2 k3 k4⟩) k1 k2 k4⟩
    have h0 : X Z := ⟨⟨⟨hN.1, trivial, trivial, trivial, trivial⟩, le_lt (Z_le _) (hs.lt Z)⟩,
      fun _ _ _ _ _ _ _ => trivial⟩
    have ⟨⟨h, _⟩, H⟩ := iter_ind (step _ h0) step v
    refine ⟨h, fun u y e _ he he' hB => ?_⟩
    have ⟨e1, h1, h2, K⟩ := btw_P1 he he' hB
    exact K (H u y e1 h1 h2)
  | c0 _ _ ih =>
    intro hN v hv
    have ⟨h1, h2⟩ := ih hN.1 v hv
    refine ⟨⟨h1, trivial, trivial, trivial, trivial⟩, fun u y e H he he' hB => ?_⟩
    obtain ⟨e0, _, _, rfl, he, he'⟩ := btw0 he he'
    exact ⟨trivial, fun k => have ⟨h3, h4, _⟩ := hB.2 (le_le k he)
      ⟨le_lt (Z_le _) h3, h2 u y e0 H he he' h4, trivial⟩⟩
  | c1 _ hl hs ih =>
    intro hN v hv
    have h := ih hN.2.1 v hv
    refine ⟨h.P1 hs hN fun l e => absurd_le (hl l e), fun u y e H he he' hB => ?_⟩
    have ⟨e1, h1, h2, K⟩ := btw_P1 he he' hB
    exact K fun _ => h.2 u y e1 H h1 h2
  | c2 hs ih =>
    intro hN v hv
    have ⟨h1, h2⟩ := ih hN.2.2.1 v hv
    refine ⟨⟨hN.1, hN.2.1, h1, hN.2.2.2.1, lt_self h1 (trans (hs.lt v) hN.2.2.2.2)⟩,
      fun u y e H he he' hB => ?_⟩
    obtain ⟨_, e2, rfl, h3 | ⟨rfl, h3⟩, h4⟩ := btw1 he he'
    · exact absurd_le h3 (h4.imp id And.left)
    · exact ⟨h2 u y e2 H h3 (h4.resolve_left (irrefl _)).2 hB.1, hB.2⟩

theorem Sh.Om_lt {s : T} {d : Cof} {g : T → T} (h : Sh s d g) :
    isNF s → ∀ l, d = .Om l → l < lv s := by
  induction h with
  | one | succ | lim => exact nofun
  | Om h => exact fun | _, _, rfl => h.lt Z
  | c0 _ _ ih => exact fun h l e => lt_le (ih h.1 l e) (lv_mono (s0_lt _ Z Z))
  | c1 _ hl => exact fun _ => hl
  | c2 _ ih => exact fun h l e => lt_le (ih h.2.2.1 l e) (lv_mono h.2.2.2.2)

theorem fund_spec {s : T} (h : isNF s) (h0 : lv s = Z) (t : T) :
    (isNF (fund s t) ∧ lv (fund s t) = Z) ∧
      ∀ x, isNF x → x < s → ∃ t, x ≤ fund s t ∧ fund s t < s := by
  by_cases hs : s = Z
  · subst hs; exact ⟨⟨trivial, rfl⟩, fun x _ h => (not_lt_Z x h).elim⟩
  have hs := sh s hs
  have h1 := hs.Om_lt h
  have h2 {t} (h : t < s) : lv t = Z := (h0 ▸ lv_mono h).resolve_left (not_lt_Z _)
  revert hs h1
  cases dom s with
  | zero => exact fun h => absurd rfl h.ne_zero
  | one => exact fun hs _ => ⟨⟨(hs.nice h t nofun).1, h2 (hs.lt t)⟩,
      fun x hx h => ⟨Z, hs.cof x hx h, hs.lt Z⟩⟩
  | om => exact fun hs _ => ⟨⟨(hs.nice h t nofun).1, h2 (hs.lt t)⟩,
      fun x hx h => (hs.cof x hx h).elim fun t h => ⟨t, .inl h, hs.lt t⟩⟩
  | Om l => exact fun _ h => (not_lt_Z l (h0 ▸ h l rfl)).elim

end T
