import ProximityPrize.SubmissionLower.AxisCost89
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
namespace Research6966.AxisWitness89
noncomputable section
open K1_14 K1_14_3 Polynomial Finset
open K1_14_1 (PoleData CRTLift)
open Research6969 Lower6960
open Far6969RescueGeometry (Model Family word)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open KoalaRect (axisDegree)
open PadeNativeQuotient (Native axis)
open scoped Polynomial Classical
abbrev view89 : Shape := ⟨2978,4145,900,491000⟩
structure ThinLaw89 : Prop where
  single : ∀ {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {q : Surface} (geo : Parent q)
    (pass : TerminalBanks.Pass Crt word 179516 view89 q)
    {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible H) (de : 33 ≤ H.natDegree)
    (hz : 2100 ≤ KoalaRect.axisDegree H 1) (hm : KoalaRect.axisDegree H 1 ≤ 12000)
    {G : Pade.Row SeedField} (gp : G.primitive) (N : Native G)
    (owner : N.poly ∈ q.asIdeal),
    ∃ G' : Pade.Row SeedField, G'.primitive ∧ G'.graphDegree ≤ 6 ∧
      ∃ N' : Native G', N'.poly ∈ q.asIdeal ∧
        (G'.graphDegree = 6 → axis N'.poly 0 ≤ 99 ∧ axis N'.poly 1 ≤ 60)

  multiple : ∀ {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {q r : Surface} (geo : Parent q) (geo' : Parent r)
    (pass : TerminalBanks.Pass Crt word 179516 view89 q)
    (pass' : TerminalBanks.Pass Crt word 179516 view89 r)
    {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible (H.map (algebraMap K1_14.Seeds SeedField)))
    (de : 33 ≤ H.natDegree) (hz : 2100 ≤ KoalaRect.axisDegree H 1)
    {y v w : SeedClosure} (hit : OnSeedFibre q y v) (bad : OnSeedFibre r y w)
    (neq : v ≠ w), False

theorem narrow89 (law : ThinLaw89)
    {b : Book} {w t g : ℕ} (d : dual89 b w t)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt view89 b.fee b.ordinateCredit b.seedCredit g b.seedMass w)
    (loH : 2394 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2619)
    (pr : ProjectedProduct P.parents P.projected)
    (lo : 33 ≤ P.projected.natDegree) (hi : P.projected.natDegree ≤ 54) :
    Γ.card ≤ t ∨ ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      (∃ N : Native G, G.graphDegree = 6 → K1_14_2_2_2_1.seedDegree N.poly ≤ 159) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents)
        (P.projected.natDegree-33+G.graphDegree) := by
  by_cases big : ∃ H : Equation, H ∣ P.projected ∧ Irreducible H ∧ 33 ≤ H.natDegree
  swap
  · refine Or.inl (price_small_parts89 d F Crt P (by omega) pr lo hi ?_)
    intro H hd ir
    by_contra le
    exact big ⟨H,hd,ir,by omega⟩
  obtain ⟨H,⟨R,eq⟩,ir,h⟩ := big
  by_cases cash : axisDegree H 1 < 2100
  · exact Or.inl (price_pair89 d F Crt P (by omega) pr lo hi eq h cash)
  obtain ⟨q,hq,pq,iq⟩ := projected_factor89 P.geo pr eq ir h
  have hz : 2100 ≤ axisDegree H 1 := by omega
  have hr := right_ne_zero_of_mul (eq ▸ pr.primitive.ne_zero : H*R ≠ 0)
  have hc := P.axis_cap 1
  rw [eq,KoalaRect.axisDegree_mul ir.ne_zero hr] at hc
  have same (r : Surface) (mem : r∈P.parents) (y v z : SeedClosure)
      (hit : OnSeedFibre q y v) (bad : OnSeedFibre r y z) : v=z := by
    by_contra neq
    exact law.multiple loH hiH Crt (word M) (P.geo _ hq) (P.geo _ mem)
      (P.terminal _ hq) (P.terminal _ mem) pq iq h hz hit bad neq
  obtain ⟨G,gp,N,owner⟩ := scalar_row89 (P.geo _ hq) (same _ hq)
  have wlim := d.2.2.2.1
  obtain ⟨U,up,cap,T,good,short⟩ := law.single loH hiH Crt (word M) (P.geo _ hq)
    (P.terminal _ hq) pq ir h hz (by omega) gp N owner
  have bound := control_pair89 (P.geo _ hq) pq iq pr eq T good same
  refine Or.inr ⟨U,up,cap,⟨T,?_⟩,?_⟩
  · intro six
    have lim := short six
    exact (Axis88.seedDegree_le_axis_sum T.poly).trans (Nat.add_le_add lim.1 lim.2)
  intro s v ok
  have deg := congrArg natDegree eq
  rw [natDegree_mul ir.ne_zero hr] at deg
  exact (bound s v ok).trans (by omega)
end
end Research6966.AxisWitness89

