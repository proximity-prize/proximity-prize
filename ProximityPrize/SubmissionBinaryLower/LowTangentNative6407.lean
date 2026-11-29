import ProximityPrize.SubmissionBinaryLower.LowTangentJets6407
import ProximityPrize.SubmissionBinaryLower.OrderOneProfile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407LowTangent

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6402HardFactor B6402MixedDegree
open B6407Table4Common B6407OffPlaneTangent B6407NativeLabelAssembly B6407Prefix
open B6401ListAndMCA (evalZBiPoly)
open B6407OrderOneProfile B6407TerminalResultant
open B6401Params (Ndom)
open B6407HybridP64 (linePow eval_linePow)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

private theorem shape_of_native {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    d.D.F=(C d.D.f0+C d.D.f1*X : ContactPoly K) := by
  have ds : d.D.F.natDegree≤1 := by
    rw [d.contact]
    unfold evalZContact
    exact natDegree_map_le.trans f.slope.le
  apply Polynomial.ext
  intro j
  rcases j with _|⟨j⟩
  · simp [KerD45Data.f0,KerD45Data.f1]
  rcases j with _|⟨j⟩
  · simp [KerD45Data.f0,KerD45Data.f1,coeff_mul_X]
  rw [coeff_eq_zero_of_natDegree_lt (ds.trans_lt (by omega))]
  simp [coeff_mul_X]

private theorem native_coeffs {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    evalZBiPoly (f.F.coeff 0) z=d.D.f0 ∧ evalZBiPoly (f.F.coeff 1) z=d.D.f1 := by
  constructor
  · rw [KerD45Data.f0,d.contact]
    simp only [evalZContact,evalZBiPoly,coeff_map,Polynomial.coe_mapRingHom]
  · rw [KerD45Data.f1,d.contact]
    simp only [evalZContact,evalZBiPoly,coeff_map,Polynomial.coe_mapRingHom]

private theorem native_exact_zero (D : KerD45Data) (i : I) (k : D.k i=0)
    (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exp : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)) :
    ¬OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) 1 ∨
      ¬OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) 1 := by
  by_contra! both
  apply zero_native_no_raw_root D i k shape exp
  have t (F : BiPoly K) (h : OrdinaryOrder F 1) : (residue F).eval 0=0 := by
    rw [←coeff_zero_eq_eval_zero,coeff_map,Polynomial.coe_evalRingHom,←coeff_zero_eq_eval_zero]
    exact h 0 0 (by decide)
  exact ⟨t _ both.1,t _ both.2⟩

private theorem native_exact_two (D : KerD45Data) (i : I) (one : D.k i=1)
    (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exp : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1))
    (pa : OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) 2)
    (pb : OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) 2) :
    ¬OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) 3 ∨
      ¬OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) 3 := by
  obtain ⟨m,order,_,_,notAbove⟩ := raw_common_order D i shape exp (by omega)
  rw [one] at order
  rcases order with e|e
  · have eq : m=1 := by omega
    rw [eq] at notAbove
    exact (notAbove.elim (fun h=>h pa) (fun h=>h pb)).elim
  · have eq : m=2 := by omega
    rwa [eq] at notAbove

private theorem native_tangent_nonzero (D : KerD45Data) (i : I) (m : ℕ) (even : m%2=0)
    (a : OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) m)
    (b : OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) m)
    (exactOrder : ¬OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) (m+1) ∨
      ¬OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) (m+1)) :
    initial (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) m+
      X*initial (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) m≠0 := by
  obtain ⟨v,dv⟩ := blow_divisible _ m a
  obtain ⟨w,dw⟩ := blow_divisible _ m b
  rw [initial_residue _ _ _ dv,initial_residue _ _ _ dw]
  have ve := residual_even _ v m
    (fun j odd jl => native_shift_constant_parity D i (m-j) j (by omega) odd) dv
  have we := residual_even _ w m
    (fun j odd _ => by rw [native_shift_slope_parity D i j odd,coeff_zero]) dw
  exact even_sum_nonzero _ _ ve we
    (exactOrder.elim (fun h => Or.inl (reduced_nonzero_of_exact _ _ _ a h dv))
      (fun h => Or.inr (reduced_nonzero_of_exact _ _ _ b h dw)))

def cutoff {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i=0 then 0 else 2

noncomputable def siteTangent {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :=
  tangentAt f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (cutoff f i)

def SiteOrder {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : Prop :=
  ∀ k j a : ℕ,k<2 → j+a<cutoff f i →
    seedJet f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) k j a=0

/-- The chosen clean zero-P0 record certifies that the generic lower
jets vanish at every marked regular one-site. -/
theorem native_site {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (clean : LowerJetsStable f z) (s : KerD45Syzygy d.D) (p0 : s.P0=0)
    (R T : L) (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (i : I) (mark : f.k i=0 ∨ (f.k i=1 ∧ ¬B6407LabelFibre.exceptional f i)) :
    siteTangent f i≠0 ∧ SiteOrder f i := by
  classical
  let m := cutoff f i
  have mcap : m≤2 := by unfold m cutoff; split_ifs <;> decide
  obtain ⟨oa,ob,above,meven⟩ :
      OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (d.D.y i) d.D.f0) m ∧
      OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (d.D.y i) d.D.f1) m ∧
      (¬OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (d.D.y i) d.D.f0) (m+1) ∨
      ¬OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (d.D.y i) d.D.f1) (m+1)) ∧ m%2=0 := by
    rcases mark with zero | ⟨one,reg⟩
    · have hm : m=0 := by simp [m,cutoff,zero]
      rw [hm]
      exact ⟨fun a b h => (by omega : False).elim,fun a b h => (by omega : False).elim,
        native_exact_zero d.D i (d.orders ▸ zero) (shape_of_native d) (d.exactOrder i),rfl⟩
    · have hm : m=2 := by simp [m,cutoff,one]
      have ko : d.D.k i=1 := d.orders ▸ one
      have nz : d.D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0 :=
        fun e => reg ((d.slopeFibre i).mp e)
      have dbl := order_one_double_of_zero_P0_nonzero_fibre s p0 i ko nz (fun _ => ⟨R,T,normal⟩)
      obtain ⟨a,b⟩ := raw_double_of_order_one i ko dbl
      rw [hm]
      exact ⟨a,b,native_exact_two d.D i ko (shape_of_native d) (d.exactOrder i) a b,rfl⟩
  have centre : (linePow u₀ u₁ q i).eval z=d.D.y i := by rw [eval_linePow,d.received]
  have forms := native_coeffs d
  constructor
  · intro h
    have e := tangentAt_specialize f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) z m
    rw [centre,forms.1,forms.2] at e
    change ((siteTangent f i).map (evalRingHom z))=_ at e
    rw [h,Polynomial.map_zero] at e
    exact native_tangent_nonzero d.D i m meven oa ob above e.symm
  · intro k j a hk ja
    refine clean i k j a hk (ja.trans_le mcap) ?_
    rw [seedJet_specialize,centre]
    have vl : a+j<m := by omega
    interval_cases k
    · rw [forms.1]; exact oa a j vl
    · rw [forms.2]; exact ob a j vl

/-- Once the generic lower jets vanish, the equation applies to every fitting
graph at the site, regardless of its own syzygy branch. -/
theorem tangent_roots {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (i : I) (order : SiteOrder f i) (hit : i∈Az) :
    ((siteTangent f i).map (evalRingHom z)).eval ((taylor (BinaryIRSProfile.domain i) P).coeff 1)=0 := by
  let m := cutoff f i
  let x := BinaryIRSProfile.domain i
  let y := d.D.y i
  have centre : (linePow u₀ u₁ q i).eval z=y := (eval_linePow ..).trans (d.received i).symm
  have forms := native_coeffs d
  have ao (k j a : ℕ) (hk : k<2) (ha : j+a<m) :
      ((shiftBi x y (evalZBiPoly (f.F.coeff k) z)).coeff j).coeff a=0 := by
    have eq := seedJet_specialize f.F x (linePow u₀ u₁ q i) z k j a
    rw [centre,order k j a hk ha,eval_zero] at eq
    exact eq.symm
  have a : OrdinaryOrder (shiftBi x y d.D.f0) m := by
    intro a j aj
    have eq := ao 0 j a (by decide) (by omega)
    rwa [forms.1] at eq
  have b : OrdinaryOrder (shiftBi x y d.D.f1) m := by
    intro a j aj
    have eq := ao 1 j a (by decide) (by omega)
    rwa [forms.2] at eq
  obtain ⟨v,dv⟩ := blow_divisible _ m a
  obtain ⟨w,dw⟩ := blow_divisible _ m b
  have fit : P.eval x=y := by
    rw [←d.message]
    apply (d.fullFits i).mp
    rwa [d.fitSet]
  have on : d.D.f0.eval P=d.D.f1.eval P*P.derivative := by
    have ev : evalContact d.D.F d.D.P=0 := by
      unfold KerD45Data.F
      exact d.D.hFvan
    have van : evalContact d.D.F P=0 :=
      (congrArg (evalContact d.D.F) d.message).symm.trans ev
    rw [shape_of_native d] at van
    simp only [evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at van
    have z0 := CharTwo.add_self_eq_zero (d.D.f1.eval P*P.derivative)
    linear_combination van-z0
  have r := residue_of_fitting_graph m d.D.f0 d.D.f1 v w x y dv dw P fit on
  unfold siteTangent
  rw [tangentAt_specialize,centre,forms.1,forms.2,initial_residue _ _ _ dv,initial_residue _ _ _ dw,
    eval_add,eval_mul,eval_X,r,mul_comm ((taylor x P).coeff 1)]
  exact CharTwo.add_self_eq_zero _

end ProximityPrize.SubmissionBinaryLower.B6407LowTangent
