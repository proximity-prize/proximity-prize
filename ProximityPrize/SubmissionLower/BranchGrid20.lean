import ProximityPrize.SubmissionLower.BranchCodec20
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace aaa.adI.dfC
open aap aap.bF8 bGf Biv Biv.dFC aab aab.bFZ

local infixl:65 " +ₘ " => Nat.add
local infixl:65 " -ₘ " => Nat.sub
local infixl:70 " *ₘ " => Nat.mul
local infixl:70 " /ₘ " => Nat.div
local infixr:80 " ^ₘ " => Nat.pow

private def raw20 (b u a w m d j A W : ℕ) : ℕ :=
  atom A fun A =>
  atom (W ^ₘ 2) fun W₂ =>
  let W₃ := W ^ₘ 3
  let S := 6 *ₘ u *ₘ W₂ *ₘ (a +ₘ 3) +ₘ (12 *ₘ u *ₘ A *ₘ W +ₘ 6 *ₘ b *ₘ W₂ -ₘ 11 *ₘ u *ₘ W₂) *ₘ (w +ₘ 3)
  let G := 9 *ₘ (2 *ₘ d *ₘ W₂ +ₘ j *ₘ W *ₘ (4 *ₘ A -ₘ 3 *ₘ W))
  let V := 18 *ₘ u *ₘ A *ₘ W₂ +ₘ 6 *ₘ b *ₘ W₃ -ₘ 11 *ₘ u *ₘ W₃
  (S -ₘ m *ₘ G) ^ₘ 3 /ₘ (216 *ₘ V ^ₘ 2)

private def far20 (b u a w m : ℕ) :=
  atom (max 1 (u *ₘ (u *ₘ (w +ₘ 3) -ₘ 6 *ₘ (2 *ₘ m)))) fun W =>
  raw20 b u a w m 2 4
    (max (W +ₘ 1) (u ^ₘ 2 *ₘ (a +ₘ 3) +ₘ 12 *ₘ b *ₘ m -ₘ 10 *ₘ u *ₘ m)) W

private def near20 (b u a w m d : ℕ) :=
  atom (max 1 (u *ₘ (u *ₘ (w +ₘ 3) -ₘ 6 *ₘ m))) fun W =>
  raw20 b u a w m d 2
    (max (W +ₘ 1) (u ^ₘ 2 *ₘ (a +ₘ 3) +ₘ 6 *ₘ b *ₘ m -ₘ (2 +ₘ 3 *ₘ d) *ₘ u *ₘ m)) W

private def ptS (b u a w m d : ℕ) :=
  atom m fun m => max (near20 b u a w m d) (far20 b u a w m)

private def stemCost20 (b u a w m l d σ : ℕ) :=
  max ((l+1-m)*max (raw20 b u a w m d 3 (dSr b u a w m d) (dSu u w m)) (far20 b u a w m))
    (dSc (fun r => (l+1-r*m)*near20 b u a w m (aQI σ d u r)) (dR8 σ d u))

private theorem stemCost20_eq : stemCost20=dSm := rfl

private def quote20 (b u a w l k d σ : ℕ) :=
  if 5*(357679*a)+(w/3)*10000000 ≤ 1100000000*(k+1)
    then stemCost20 b u a w (k+1) l d σ
    else (l-k)*ptS b u a w (k+1) d

private theorem quote20_eq : quote20=dSl := by
  unfold quote20 dSl
  rw [stemCost20_eq,show ptS=deO from rfl]

private theorem atom20 {α : Sort _} (n : ℕ) (f : ℕ → α) : atom n f = f n := rfl

private def quota20 (p m n k y l e ε : ℕ) : Bool :=
  atom (p *ₘ y *ₘ y -ₘ 1096 *ₘ (1096 *ₘ (m +ₘ n) +ₘ n *ₘ y)) fun R =>
  atom (39 *ₘ 1096 *ₘ m *ₘ 47205 *ₘ y *ₘ y +ₘ 1) fun B =>
  atom (47205 *ₘ e) fun P =>
  atom ((38 *ₘ y +ₘ 40 *ₘ (1096 *ₘ k)) *ₘ (y -ₘ 1096 *ₘ k)) fun W =>
  Nat.ble B (R *ₘ W) && Nat.ble (ε *ₘ B) (R *ₘ P *ₘ (78 *ₘ (1096 *ₘ l))) &&
    Nat.ble ((ε *ₘ B -ₘ R *ₘ P *ₘ (76 *ₘ y +ₘ 2 *ₘ (1096 *ₘ k))) ^ₘ 2)
      (152 *ₘ R *ₘ P ^ₘ 2 *ₘ (R *ₘ W -ₘ B))

private theorem quota20_eq : quota20=dRX.aNg := by
  funext p m n k y l e ε
  apply Bool.eq_iff_iff.mpr
  simp only [quota20, dRX.aNg, atom20, Nat.ble_eq, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rfl

private def snap20 (row : ai8) (b u a w l e p k y : ℕ) : Bool :=
  decide (0<k ∧ 1096*k<y ∧ y≤1096*l) &&
    quota20 p (ai8.both row b u a w l) (ai8.aaE row b u l) k y l e row.aaN

private def post20 (s agx : ℕ) (row : ai8) (b u a w l e p k y : ℕ) : Bool :=
  decide (0<k ∧ 1096*k<y ∧ y≤1096*l) &&
    quota20 p (dRY.dR2 s agx a w l) (dRY.dR3 s agx b u l) k y l e row.aaN

private theorem snap20_eq : snap20=dRX.cfE := by
  unfold snap20 dRX.cfE
  rw [quota20_eq]

private theorem post20_eq : post20=dRY.cfE := by
  unfold post20 dRY.cfE
  rw [quota20_eq]

private def bank20 (dep σ : ℕ) (o : aiH) (row : ai8) (b u a w l e p : ℕ) : Bool :=
  decide (0<e ∧ 12*b*a<2130706433 ∧ l<4000000) &&
  ai9.test o (snap20 row b u a w l e p)
    (fun k => quote20 b u a w l k dep σ)
    (ai6.initial a w b u l) l (ai5.last 6 row.q u w)

private theorem bank20_eq : bank20=bGh.test := by
  unfold bank20 bGh.test
  rw [quote20_eq,snap20_eq]

private def f9J (o : aiH) (row : ai8) (b u a w l e p : ℕ) : Bool :=
  decide (0<e ∧ 12*b*a<2130706433 ∧ l<4000000) &&
  ai9.test o (cfA.cfE row b u a w l e p)
    (fun k => (l-k)*ptS b u a w (k+1) ((b+3)/4))
    (ai6.initial a w b u l) l (ai5.last 6 row.q u w)

private theorem panel20_eq : f9J=cfn.test := rfl

private def beam20 (dep : ℕ) (o : aiH) (row : ai8) (b u a w l e p : ℕ) : Bool :=
  decide (0<e ∧ 12*b*a<2130706433 ∧ l<4000000) &&
  ai9.test o (snap20 row b u a w l e p)
    (fun k => (l-k)*ptS b u a w (k+1) dep)
    (ai6.initial a w b u l) l (ai5.last 6 row.q u w)

private theorem beam20_eq : beam20=dFY.test := by
  unfold beam20 dFY.test
  rw [snap20_eq,show ptS=deO from rfl]

private def arch20 (dep σ agx : ℕ) (o : aiH) (row : ai8) (b u a w l e p : ℕ) : Bool :=
  decide (0<e ∧ 12*b*a<2130706433 ∧ l<4000000) &&
  ai9.test o (post20 σ agx row b u a w l e p)
    (fun k => (l-k)*ptS b u a w (k+1) dep)
    (ai6.initial a w b u l) l (ai5.last 6 row.q u w)

private theorem arch20_eq : arch20=bGi.test := by
  unfold arch20 bGi.test
  rw [post20_eq,show ptS=deO from rfl]

variable {G : Goal} {b u N i j m n r d σ agx p m₀ : ℕ} {z : Rule} {f : dFG}

private def padLeaf20 (b u r i j m n p : ℕ) (row : ai8) (z : Rule) (pack : Bundle) : Bool :=
  f9J pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
    pack.v.dFZ b u i j m n r pack.o.cap z

theorem padGrid20 (m₀ : ℕ) (f : dFG) (xs : dFH)
    (h : dFQ b u N m₀ f=true)
    (hx : dFK (fun l h => padLeaf20 b u r l h m n f.p
      (dFR b u f) (z.dFI b)) j i xs=true) :
    aj0 (dck b u N) b i j r m n z := by
  apply dFO m₀ f xs h
  unfold padLeaf20 at hx
  unfold cfm.Pad.check
  simpa only [dF0,panel20_eq] using hx

private def ridgeLeaf20 (dep b u r i j m n p : ℕ) (row : ai8) (z : Rule) (pack : Bundle) : Bool :=
  beam20 dep pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
    pack.v.dFZ b u i j m n r pack.o.cap z

theorem ridgeGrid20 (f : dFG) (xs : dFH)
    (h : f.dFW 2 1 u b u N=true)
    (hx : dFK (fun l h => ridgeLeaf20 d b u r l h m n f.p
      (f.dFX 2 1 u b u) (z.dFI b)) j i xs=true) :
    aj0 (dfE d b u N) b i j r m n z := by
  apply dFT f xs h
  unfold ridgeLeaf20 at hx
  unfold bCH.check
  simpa only [dF0,beam20_eq] using hx

private def stemLeaf20 (dep σ agx b u r i j m n p : ℕ) (row : ai8) (z : Rule) (pack : Bundle) : Bool :=
  (if agx=0 then bank20 dep σ pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
      decide (pack.v.m ≤ 2*pack.v.a)
    else arch20 dep σ agx pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p) &&
    pack.v.dFZ b u i j m n r pack.o.cap z

theorem stemGrid20 (f : dFG) (xs : dFH)
    (h : f.dFW 2 1 u b u N=true)
    (he : bCJ.dFM σ agx b u N f.p)
    (hx : dFK (fun l h => stemLeaf20 d σ agx b u r l h m n f.p
      (f.dFX 2 1 u b u) (z.dFI b)) j i xs=true) :
    aj0 (bCJ.bGd d σ agx b u N) b i j r m n z := by
  apply dFU f xs h he
  unfold stemLeaf20 at hx
  unfold bCJ.check
  simpa only [dF0,bank20_eq,arch20_eq] using hx
end aaa.adI.dfC
end
