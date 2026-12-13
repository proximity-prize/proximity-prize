import ProximityPrize.SubmissionBinaryLower.ReceiverNativeOddPole6411
import ProximityPrize.SubmissionBinaryLower.ReceiverExteriorRho6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6401ListAndMCA (evalZBiPoly)
open B6401ContactKerD B6401QuotInterp B6407GradedShear B6407ScaledShearPullback B6402MixedDegree B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

theorem spatial_eval_seed6411 (p:K[X][X]) (z:K) (x:L) :
    ((p.map (Polynomial.mapRingHom jK)).eval (C x)).eval (jK z) =
    ((p.map (evalRingHom z)).map jK).eval x := by
  have sp : (p.map (Polynomial.mapRingHom jK)).map (evalRingHom (jK z))=
      (p.map (evalRingHom z)).map jK := by
    apply Polynomial.ext
    intro i
    simp only [coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,eval_map_apply]
  rw [←sp]
  have h:=Polynomial.eval_map_apply (p:=p.map (Polynomial.mapRingHom jK)) (evalRingHom (jK z)) (C x)
  simpa only [Polynomial.coe_evalRingHom,eval_C] using h.symm

theorem NativeAt.constant_specialization6411 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z:K} {p:K[X]} {A:Finset I} (h:NativeAt f z p A) :
    h.D.gj 0=((f.F.coeff 1).coeff 0).map (evalRingHom z) := by
  have ev:h.D.f1.coeff 0=h.D.gj 0 := by simpa only [Fin.val_zero,Nat.mul_zero] using h.D.f1_coeff_even 0
  have eq : h.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←h.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←ev,eq]
  simp only [evalZContact,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

/-- One actual anchor supplies a base-field polynomial with uniformly fixed leading, generic
shear and free-slope chart data at its roots. -/
theorem native_exterior_family6430 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    (hq : q=1 ∨ q=2) (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁ : K} (h₀:z₀∈S) (h₁:z₁∈S)
    (sep : z₀≠z₁) (low : LowRepresentative (native z₀ h₀))
    (geom : B6407SmallGateOrdinary.Geometry f) (clean : MiddleStable f z₀)
    (mid : (native z₀ h₀).D.gj 1=0) (large : 2*(f.WF-5242874)<S.card)
    (many : mixed q f.F + (f.WF-5242874)/3 < S.card)
    (d : K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d) :
    let D:=(native z₀ h₀).D
    ∃ ρ:K[X],ρ.Monic ∧ ρ.natDegree ≤ (D.gj 2).natDegree ∧
      (∀ x:L,(ρ.map jK).rootMultiplicity x ≤ 1) ∧
      ExteriorLoss6430 D ρ.natDegree ∧
      ∀ x:L,(ρ.map jK).eval x=0 →
        (∀ i:I,jK (BinaryIRSProfile.domain i)≠x) ∧ ((D.gj 0).map jK).eval x≠0 ∧
        ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 ∧
        ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 ∧
        (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 ∧
        (d.map (Polynomial.mapRingHom jK)).eval (C x)=0 := by
  classical
  let n₀:=native z₀ h₀
  let a:=(f.F.coeff 1).coeff 4
  obtain ⟨ρ,mon,bounded,simple,count,good⟩:=native_exterior_rho6411 n₀.D mid
  obtain ⟨recv,g,u,v,E,gn,cap,exc,_,rep,der,cop,_⟩ :=
    native_receiver_pencil_full6411 hq S P Az native h₀ h₁ sep low geom clean mid large
  let z0 : ↥S := ⟨z₀,h₀⟩
  let G : Finset K := ((Finset.univ : Finset (↥S)) \ E).image Subtype.val
  have gcard:G.card=S.card-E.card := by
    rw [show G = ((Finset.univ : Finset (↥S)) \ E).image Subtype.val from rfl,
      Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_coe]
  have room : mixed q f.F<G.card:=by rw [gcard];omega
  have μn : jK (Ndom.coeff 1)≠0 := (_root_.map_ne_zero jK).mpr locator_structure.2.1
  have anz (z:↥S) : ((native z.val z.property).D.gj 2).map jK≠0 :=
    (Polynomial.map_ne_zero_iff (jK).injective).mpr (native z.val z.property).D.g2_ne_zero
  refine ⟨ρ,mon,bounded,simple,count,?_⟩
  intro x hx
  obtain ⟨odd,away,cx⟩:=good x hx
  have nx : (Ndom.map jK).eval x≠0:= map_locator_at x away
  let m:=((n₀.D.gj 2).map jK).rootMultiplicity x
  have two : 2 ≤ m:=by
    have key := (receiver_odd_exterior_pole _ _ _ _ _ _ _ x μn (anz z0) gn nx cx odd (der z0) (rep z0)).2
    change 4*_+1=3*m at key
    omega
  have fixed (z':K) (hz:z'∈G) : (X-C x)^m∣(a.map (evalRingHom z')).map jK := by
    obtain ⟨s,hs,rs⟩:=Finset.mem_image.mp hz
    subst z'
    have hh: s∉E:=(Finset.mem_sdiff.mp hs).2
    dsimp only [a]
    rw [←(native s.val s.property).leading_specialization]
    exact anchor_pole_persists6411 _ _ _ _ _ _ _ _ _ _ _ x μn (anz z0) gn nx cx odd
      (der z0) (rep z0) (anz s) (cop s hh) (der s) (rep s)
  have spec : n₀.D.gj 2=a.map (evalRingHom z₀):=n₀.leading_specialization
  have em : ((a.map (evalRingHom z₀)).map jK).rootMultiplicity x=m:=by rw [←spec]
  have un : ((a.map (evalRingHom z₀)).map jK)≠0:=by rw [←spec];exact anz z0
  have van:=native_odd_fixed_jet6411 jK a d red G (fun i=>(coefficient_mixed_height f.F q _ 1 4 i le_rfl).trans_lt room)
    z₀ x un m em odd two fixed
  have nz : ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 := by
    intro z
    have eq:=spatial_eval_seed6411 ((f.F.coeff 1).coeff 0) z₀ x
    rw [z,eval_zero,←NativeAt.constant_specialization6411 n₀] at eq
    exact cx eq.symm
  exact ⟨away,cx,nz,van⟩

theorem native_exterior_family6411 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    (hq : q=1 ∨ q=2) (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁ : K} (h₀:z₀∈S) (h₁:z₁∈S)
    (sep : z₀≠z₁) (low : LowRepresentative (native z₀ h₀))
    (geom : B6407SmallGateOrdinary.Geometry f) (clean : MiddleStable f z₀)
    (mid : (native z₀ h₀).D.gj 1=0) (large : 2*(f.WF-5242874)<S.card)
    (many : mixed q f.F + (f.WF-5242874)/3 < S.card)
    (d : K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d) :
    let D:=(native z₀ h₀).D
    ∃ ρ:K[X],ρ.Monic ∧ ρ.natDegree ≤ (D.gj 2).natDegree ∧
      (∀ x:L,(ρ.map jK).rootMultiplicity x ≤ 1) ∧
      (denominator (D.gj 2)).natDegree ≤ ρ.natDegree+D.n0+(nativeFiniteOneSites D).card+
        B6407H16Total.nativeExceptional D+D.n3+(D.W_F-wY+1-B6407P0Profile.fitLoad D) ∧
      ∀ x:L,(ρ.map jK).eval x=0 →
        (∀ i:I,jK (BinaryIRSProfile.domain i)≠x) ∧ ((D.gj 0).map jK).eval x≠0 ∧
        ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 ∧
        ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 ∧
        (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 ∧
        (d.map (Polynomial.mapRingHom jK)).eval (C x)=0 := by
  obtain ⟨ρ,mon,bounded,simple,count,good⟩ :=
    native_exterior_family6430 hq S P Az native h₀ h₁ sep low geom clean mid large many d red
  exact ⟨ρ,mon,bounded,simple,count.weaken,good⟩

#print axioms native_exterior_family6430
#print axioms native_exterior_family6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
