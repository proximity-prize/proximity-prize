import ProximityPrize.SubmissionBinaryLower.BlockDarbouxScaledRaw51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxScaledClear51
set_option autoImplicit false
section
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
namespace Twin.Cool.Link.Root.Shift51
noncomputable section

open ProximityPrize.SubmissionBinaryLower.Darboux51 (Wform Draft Raw proportional)
open Family47 (Mi)
open Family47.Span47 Family47.Span47.Square
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
variable {S:KerD45Syzygy D} {f:Twin S} {k:Cool f} {v:Link k}

section
theorem scaledContent (f:Twin S) {T C0:K[X]} (tn:T≠0)
    (ca:C0∣T^2*D.gj 2) (cb:C0∣T^2*D.gj 1) (cc:C0∣T^2*D.gj 0):
    3*C0.natDegree≤4*(tags47 D).card+f.E.natDegree+6*T.natDegree:=by
   let G:=EuclideanDomain.gcd (T^2) C0
   let U:=EuclideanDomain.gcdA (T^2) C0
   let V:=EuclideanDomain.gcdB (T^2) C0
   have ge:G=T^2*U+C0*V:=EuclideanDomain.gcd_eq_gcd_ab _ _
   have gn:G≠0:=ne_zero_of_dvd_ne_zero (pow_ne_zero 2 tn) (EuclideanDomain.gcd_dvd_left _ _)
   obtain ⟨B,h⟩:=(show G∣C0 from EuclideanDomain.gcd_dvd_right _ _)
   have red (a:K[X]) (da:C0∣T^2*a):B∣a:=by
     obtain ⟨b,hb⟩:=da
     refine ⟨U*b+V*a,?_⟩
     apply mul_left_cancel₀ gn
     linear_combination a*ge+U*hb+(U*b+V*a)*h
   have he:=contentHeight51 f (red _ ca) (red _ cb) (red _ cc)
   have gc:=natDegree_le_of_dvd (show G∣T^2 from EuclideanDomain.gcd_dvd_left _ _) (pow_ne_zero 2 tn)
   rw [natDegree_pow] at gc
   rw [h]
   have:=natDegree_mul_le (p:=G) (q:=B)
   omega

theorem odd (f:Twin S) {w4 w3 w2 w1 w0 p q r s M T C0:K[X]} {F:BiPoly K}
    (d:Raw Ndom (T^2*D.gj 2) (T^2*D.gj 1) (T^2*D.gj 0) (delta S) S.R w4 w3 w2 w1 w0 p q r s f.μ)
    (wn:Darboux51.quartic (T^2*D.gj 2) (T^2*D.gj 1) (T^2*D.gj 0)*dXBi (Wform w4 w3 w2 w1 w0)+
      F*(Wform w4 w3 w2 w1 w0).derivative=
      dXBi (Darboux51.quartic (T^2*D.gj 2) (T^2*D.gj 1) (T^2*D.gj 0))*Wform w4 w3 w2 w1 w0+
      (Wform w4 w3 w2 w1 w0)^2)
    (b:Data51 f w4 w3 w2 w1 w0 M T) (tn:T≠0)
    (many:2097150+2*cost D+4*T.natDegree<2*M.natDegree)
    (ca:C0∣T^2*D.gj 2)
    (all:∀x y:K[X],T^2*D.gj 2*y=x*w4→ C0∣x)
    (lower:4*(tags47 D).card+f.E.natDegree+6*T.natDegree<3*C0.natDegree):w3≠0:=by
  intro z
  subst w3
  have h:=d.even_of_zero ndomN
  subst w1
  have ordinary:=b.ordinary
  rw [mul_zero,add_zero] at ordinary
  have mw:=b.md.dvd_of_dvd_mul_left ordinary
  have ab:((T^2*D.gj 2)*(T^2*D.gj 1)).derivative≠0:=by
     rw [sqDeriv,←f.q2]
     exact mul_ne_zero (pow_ne_zero 4 tn) (pow_ne_zero 2 f.qn)
  have a:=sqDegree T (D.gj 2)
  have m:=sqDegree T (D.gj 1)
  have a':=(degABC D).1
  have m':=(degABC D).2.1
  norm_num [wY] at m'
  have h4:=b.d4
  have h2:=b.d2
  obtain ⟨mb',mc'⟩:=proportional f.md f.mn (mul_ne_zero (pow_ne_zero 2 tn) D.g2_ne_zero) ab wn b.mn
    (dvd_mul_of_dvd_right b.mb _) mw (by omega) (by omega)
  exact (not_le_of_gt lower) (scaledContent f tn ca (all _ _ mb') (all _ _ mc'))

end
section

variable (u:Root v)

end
section

end
section

variable {F:Type*} [Field F] (i:K→+*F) (x:F)

end
section
end
section

def twist (T ψ a w:K[X]):=T^2*w+T*ψ*a

theorem form (T ψ a b c w4 w3 w2 w1 w0:K[X]):
   Wform (twist T ψ a w4) (T^2*w3) (twist T ψ b w2) (T^2*w1) (twist T ψ c w0) =
   C (T^2)*Wform w4 w3 w2 w1 w0+C (T*ψ)*Darboux51.quartic a b c:=by
   simp only [Wform,Darboux51.quartic,twist,map_mul,map_add]
   ring

end
section
def base (S:KerD45Syzygy D):=EuclideanDomain.gcd (delta S) S.R

theorem baseN (S:KerD45Syzygy D):base S≠0:=
   ne_zero_of_dvd_ne_zero (delta_nonzero S) (EuclideanDomain.gcd_dvd_left _ _)

theorem baseCoeff (S:KerD45Syzygy D) (j:Fin 3):base S∣D.gj j:=by
   let i:=algebraMap K (AlgebraicClosure K)
   apply at4_dvd47 i (baseN S)
   intro x gjn
   have nn:=vnn i x (D.gj j)
   by_cases h:0< v4 i x (base S)
   case neg=> omega
   have b:=vdvd i x (delta_nonzero S) (show base S∣delta S from EuclideanDomain.gcd_dvd_left _ _)
   have d:0< v4 i x (delta S):=by omega
   obtain ⟨rn,rr⟩:=dR_mul i x S d
   have r:=vdvd i x rn (show base S∣S.R from EuclideanDomain.gcd_dvd_right _ _)
   have cr:=(vroot i x rn).mp (by omega)
   have dr:=dR i x S d cr
   have a:((D.gj j*S.R).derivative.map i).eval x=0:=by
     have t:=(vroot i x (delta_nonzero S)).mp d
     unfold delta at t
     rw [syzygy_derivative S j,Polynomial.map_mul,eval_mul,t,zero_mul]
   rw [derivative_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,eval_add,eval_mul,eval_mul,
      cr,mul_zero,zero_add] at a
   have g:=(mul_eq_zero.mp a).resolve_right dr
   have t:=(vroot i x gjn).mpr g
   omega

end
section

end
section

end
section

end
end
end Twin.Cool.Link.Root.Shift51
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
