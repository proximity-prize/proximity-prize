import ProximityPrize.SubmissionLower.AxisFence93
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
open PadeNativeQuotient (Native)
open scoped Polynomial Classical
abbrev view89 : Shape := ⟨2978,4145,900,491000⟩
structure ThinLaw89 : Prop where
  single : ∀ {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {q : Surface} (geo : Parent q)
    (pass : TerminalBanks.Pass Crt word 179497 view89 q)
    {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible H) (de : 31 ≤ H.natDegree)
    (hz : 1370 ≤ KoalaRect.axisDegree H 1) (hm : KoalaRect.axisDegree H 1 ≤ 12250)
    {G : Pade.Row SeedField} (gp : G.primitive) (N : Native G)
    (owner : N.poly ∈ q.asIdeal),
    ∃ G' : Pade.Row SeedField, G'.primitive ∧ G'.graphDegree ≤ 6 ∧
      ∃ N' : Native G', N'.poly ∈ q.asIdeal ∧
        K1_14_2_2_2_1.seedDegree N'.poly < seedStop93 G'.graphDegree

  multiple : ∀ {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {q r : Surface} (geo : Parent q) (geo' : Parent r)
    (pass : TerminalBanks.Pass Crt word 179497 view89 q)
    (pass' : TerminalBanks.Pass Crt word 179497 view89 r)
    {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible (H.map (algebraMap K1_14.Seeds SeedField)))
    (de : 31 ≤ H.natDegree) (hz : 1370 ≤ KoalaRect.axisDegree H 1)
    {y v w : SeedClosure} (hit : OnSeedFibre q y v) (bad : OnSeedFibre r y w)
    (neq : v ≠ w), False

theorem narrow89 (law : ThinLaw89)
    {b : Book} {w t g : ℕ} (d : dual89 b w t)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt view89 b.fee b.ordinateCredit b.seedCredit g b.seedMass w)
    (loH : 2401 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2703)
    (pr : ProjectedProduct P.parents P.projected)
    (lo : 31 ≤ P.projected.natDegree) (hi : P.projected.natDegree ≤ 61) :
    Γ.card ≤ t ∨ ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      ∃ T : Native G, K1_14_2_2_2_1.seedDegree T.poly < seedStop93 G.graphDegree ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents)
        (P.projected.natDegree-31+G.graphDegree) := by
  rcases split89 _ pr.primitive lo hi le_rfl with tiny | ⟨H,R,eq,rm,h,ir⟩
  · exact Or.inl (tiny_triple98 d F Crt P (by omega) pr lo hi tiny)
  by_cases cash : H.natDegree ≤ 30 ∨ axisDegree H 1 < 1370
  · exact Or.inl (price_pair89 d F Crt P (by omega) pr lo hi eq rm cash)
  obtain ⟨q,hq,pq,iq⟩ := projected_factor89 P.geo pr eq ir h
  have hz : 1370 ≤ axisDegree H 1 := by omega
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
  obtain ⟨U,up,cap,T,good,cut⟩ := law.single loH hiH Crt (word M) (P.geo _ hq)
    (P.terminal _ hq) pq ir h hz (by omega) gp N owner
  have bound := control_pair89 (P.geo _ hq) pq iq pr eq T good same
  refine Or.inr ⟨U,up,cap,T,cut,?_⟩
  intro s v ok
  have deg := congrArg natDegree eq
  rw [natDegree_mul ir.ne_zero hr] at deg
  exact (bound s v ok).trans (by omega)
end
end Research6966.AxisWitness89

