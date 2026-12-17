import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
import ProximityPrize.SubmissionBinaryLower.BlockFourthTJetInput50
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)

theorem joint_jet50 (x:Pin f w g P Az) {a₀:K} (h₀:a₀∈u.V) (hq:q=1∨q=2) (rt:IsCoprime (p.r a₀) v.t):
    Jet50 (x.d a₀ (u.good a₀ h₀).mem).D v.t:=by
  let d:=x.d a₀ (u.good a₀ h₀).mem
  obtain ⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.joint_charge47 x h₀ hq rt
  rw [x.m2 _ (u.good a₀ h₀).mem] at pe
  rw [x.m1 _ (u.good a₀ h₀).mem] at pm
  rw [x.c _ (u.good a₀ h₀).mem] at dc
  have l:7≤ u.V.card:=le_trans (by decide) u.size
  let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
  let z:=fun l:Fin 7=>(e l).val
  let m:=fun l:Fin 7=>u.shift47 a₀ (z l)
  let n:=fun l:Fin 7=>p.r (z l)
  have cop (i l:Fin 7) (h:i≠l):IsCoprime (v.t^2) (m l*n i-m i*n l):=by
    exact (u.joint_comp47 a₀ hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
  have ok (i:Fin 7):=T47.divis50 d.D v.t (p.r a₀) v.V p.r₁ A B M E m n i
    ((x.a a₀ (u.good a₀ h₀).mem).symm.trans pa) ((x.b a₀ (u.good a₀ h₀).mem).symm.trans pb) pm pe v.tn
    ((x.cform p a₀ (u.good a₀ h₀).mem _ _).symm.trans (u.shift_contact47 x h₀ (e i).property)) da db dc
    (p.r a₀*w.P (z i)) (C (a₀^q)+C ((z i)^q)) (by simp only [map_add,derivative_C,zero_add]) (by unfold m shift47 denom Reduced.u LinearJet.x;ring)
    (by unfold n Pencil.r LinearJet.x;linear_combination -C (a₀^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
  have sols:=T47.solve m n _ _ cop ok
  have one (R:K[X]) (h:v.t^2∣v.t*R):v.t∣R:=
    (mul_dvd_mul_iff_left v.tn).mp (by rwa [←pow_two])
  exact ⟨A,B,M,E,_,_,(x.a a₀ (u.good a₀ h₀).mem).symm.trans pa,(x.b a₀ (u.good a₀ h₀).mem).symm.trans pb,
    pm,pe,rt.symm.mul_right v.cop,sols 5,sols 3,sols 1,one _ (sols 2),one _ (sols 4),one _ (sols 6)⟩

end LinearJet.Pencil.Reduced.Equiv
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
