import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGQuot47
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Equiv
variable {U:Finset K}

open Span47

private theorem split_hasse49 {k:ℕ} {u:K→ K[X]} (h:Param47 S k u) :
    Param47 S k (fun z=>hasseDeriv 2 (u z)) := by
  intro n
  obtain ⟨p,hp,e⟩:=h (n+2)
  refine ⟨C (((n+2).choose 2:ℕ):K)*p,natDegree_mul_le.trans (by simpa using hp),?_⟩
  intro z hz
  simp only [hasseDeriv_coeff,eval_mul,eval_C,e z hz]

private noncomputable def split_row49 (κ a b c r s:K[X]) :=
  op a κ (Ndom*(b*(a*r+b*s)^2+c*((a*b).derivative)^2))

private theorem split_param49 {a b c r s : K→ K[X]} (κ:K[X])
    (ha:Param47 S 84 a) (hb:Param47 S 84 b) (hc:Param47 S 84 c)
    (hr:Param47 S 84 r) (hs:Param47 S 84 s) :
    Param47 S 588 (fun z=>split_row49 κ (a z) (b z) (c z) (r z) (s z)) := by
  have K0:=Param47.const (S:=S) κ
  have D0:=Param47.const (S:=S) Ndom
  have uq:=(ha.mul hb).deriv
  have l:=(ha.mul hr).add (hb.mul hs)
  have w:=D0.mul ((hb.mul (l.pow 2)).add (hc.mul (uq.pow 2)))
  exact (((ha.pow 2).mul (split_hasse49 w)).add
    (((ha.mul ha.deriv).add (K0.mul (ha.pow 2))).mul w.deriv)).add
    ((((ha.mul (split_hasse49 ha)).add (ha.deriv.pow 2)).add ((K0.mul ha).mul ha.deriv)).mul w)


private theorem split_num49 (σ:KerD45Syzygy D) :
    (D.gj 2*D.gj 1).derivative*σ.R =
      (σ.p.comp (X^2))*(D.gj 2*Mi D 1+D.gj 1*Mi D 2) := by
  have two : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  have a:=syzygy_derivative σ 1
  have b:=syzygy_derivative σ 2
  rw [derivative_mul] at a b ⊢
  unfold Mi
  linear_combination D.gj 2*a+D.gj 1*b-two*(D.gj 1*D.gj 2*σ.R.derivative)

private theorem split_shift49 (σ:KerD45Syzygy D) (κ:K[X]) :
    ((σ.p.comp (X^2))^2)*split_row49 κ (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 1) (Mi D 2) =
      ((D.gj 2*D.gj 1).derivative)^2*OpSite σ κ := by
  unfold split_row49 OpSite
  rw [←op_mul_flat _ _ _ _ (derivative_square _)
       (by rw [hasse2_square,derivative_comp_square,zero_pow (by decide:2≠0)]),
      ←op_mul_flat _ _ _ _ (derivative_square _)
       (by rw [hasse2_square,derivative_twice_zero,zero_pow (by decide:2≠0)])]
  apply congrArg (op _ _)
  have he:=congrArg (fun x:K[X]=>x^2) (split_num49 σ)
  linear_combination -Ndom*(D.gj 1)*he


private noncomputable def split_poly49 (g:Model u₀ u₁ q) (κ:K[X]) (t:K) :=
  split_row49 κ (((g.F.coeff 1).coeff 4).map (evalRingHom t))
    (((g.F.coeff 1).coeff 2).map (evalRingHom t))
    (((g.F.coeff 1).coeff 0).map (evalRingHom t))
    (((g.F.coeff 0).coeff 2).map (evalRingHom t))
    (((g.F.coeff 0).coeff 4).map (evalRingHom t))

private theorem split_spec49 {z:K} {V:K[X]} {A:Finset I} (d:NativeAt g z V A)
    (σ:KerD45Syzygy d.D) (κ:K[X]) :
    ((σ.p.comp (X^2))^2)*split_poly49 g κ z =
      ((d.D.gj 2*d.D.gj 1).derivative)^2*OpSite σ κ := by
  have E:=split_shift49 σ κ
  rw [(joint_special47 d 2).1,(joint_special47 d 1).1,(joint_special47 d 0).1,
    (joint_special47 d 1).2,(joint_special47 d 2).2] at E
  rw [(joint_special47 d 2).1,(joint_special47 d 1).1]
  exact E


theorem split_ab49 (hq:q=1∨q=2) (win:ResidualWindow g) (many:1000≤ U.card)
    (gs:∀y∈U,Labels47 g P Az (@GTame47) y) (z:K) :
    ¬ Labels47 g P Az (@AbInput47) z := by
  rintro ⟨d,σ,f,_⟩
  have vanish (y:K) (hy:y∈U) : split_poly49 g f.κ y=0 := by
    obtain ⟨dy,sy,⟨p,q,r,R,T,A,B,inp,_⟩,_⟩:=gs y hy
    have H:=Span47.clear_normal47 sy f.κ f.mh R T inp.norm
    have e:=split_spec49 dy sy f.κ
    rw [H,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (delta_nonzero sy))
  let T:=insert z U
  have par: Param47 T 588 (split_poly49 g f.κ):=
    split_param49 f.κ (joint_param47 hq win 1 4 T) (joint_param47 hq win 1 2 T)
      (joint_param47 hq win 1 0 T) (joint_param47 hq win 0 2 T) (joint_param47 hq win 0 4 T)
  have pz:=par.interpolate (Finset.subset_insert z U) (by omega) z (Finset.mem_insert_self _ _)
  have ez:split_poly49 g f.κ z=0:= pz.trans (Finset.sum_eq_zero fun y hy=>by rw [vanish y hy,mul_zero])
  have e:=split_spec49 d σ f.κ
  rw [ez,mul_zero,←f.q2,f.oe] at e
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ f.qn))
    (mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) f.en) e.symm

end Equiv

end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

