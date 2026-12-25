import ProximityPrize.SubmissionBinaryLower.TThird60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open Polynomial B6407NativePlace B6430Wall1Hasse2 B6407TerminalResultant
local notation (priority := high) "X" => Polynomial.X
variable {F:Type*} [Field F] [CharP F 2]
set_option maxHeartbeats 1500000
private lemma der4 (p q:F[X]):(p^4*q).derivative=p^4*q.derivative:=by
 rw[derivative_mul,show (p^4).derivative=0 by rw[←hasseDeriv_one];exact hasseDeriv_pow_two_pow_of_not_dvd 2 1 (by decide) p,zero_mul,zero_add]
private lemma split4 (p q:F[X]):hasseDeriv 2 (p^4*q)=p^4*hasseDeriv 2 q:=by
 simpa [twist] using tw_four 0 p q
private lemma p3 (x:F) (J E U Q:F[X]):
 (X-C x)^5∣hasseRNum J E ((X-C x)^3*U) Q:=by
 let y0:F[X]:=X-C x
 let V:=y0*U
 have v:V.derivative=U+y0*U.derivative:=by simp[V,y0,derivative_mul]
 have d2:(y0^2*V).derivative=y0^2*V.derivative:=by
  rw[derivative_mul,show (y0^2).derivative=0 by rw[←hasseDeriv_one];exact hasseDeriv_pow_two_pow_of_not_dvd 1 1 (by decide) y0,zero_mul,zero_add]
 have h2:hasseDeriv 2 (y0^2*V)=y0^2*hasseDeriv 2 V+V:=by
  simpa [twist] using tw_sq 0 x V
 rw[show (X-C x)^3*U=y0^2*V by unfold V y0;ring]
 have hb:y0^5∣hasseT (y0^2*V) Q*J*(y0^2*V)+hasseW (y0^2*V) Q*(J.derivative*(y0^2*V)+J*(y0^2*V).derivative):=by
  refine ⟨(hasseDeriv 2 V*Q+V*hasseDeriv 2 Q)*J*U+
   (V.derivative*Q+V*Q.derivative)*J.derivative*U+
   U*Q.derivative*J*V.derivative+y0*J*Q*U.derivative^2,?_⟩
  unfold hasseT hasseW
  rw[derivative_mul,d2,h2,v]
  unfold V
  have two:(2:F[X])=0:=CharTwo.two_eq_zero
  ring_nf
  simp only[two,mul_zero,zero_mul,add_zero,zero_add]
 have ht:y0^5∣hasseD 2 J E*hasseW (y0^2*V) Q*J*(y0^2*V):=by
  refine ⟨hasseD 2 J E*(V.derivative*Q+V*Q.derivative)*J*U,?_⟩
  unfold hasseW
  rw[derivative_mul,d2]
  unfold V;ring
 exact dvd_add (dvd_mul_of_dvd_right hb _) ht
theorem h3cost65 (x:F) {J E P Q:F[X]} (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0)
 (cop:IsCoprime P Q) (Rn:hasseR J E P Q≠0) (h0:J.rootMultiplicity x=0)
 (h3:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))%4=3):
 (-1:ℤ)≤ord x (hasseR J E P Q)-|(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have hn:=(hasseR_ne_zero_iff J E P Q Jn Pn).mp Rn
 have hpq:P.rootMultiplicity x=0∨Q.rootMultiplicity x=0:=by
  by_contra h
  push Not at h
  have hP:X-C x∣P:=by rw[← pow_one (X-C x),← le_rootMultiplicity_iff Pn]; omega
  have hQ:X-C x∣Q:=by rw[← pow_one (X-C x),← le_rootMultiplicity_iff Qn]; omega
  exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' hP hQ)
 unfold hasseR
 rw[← map_mul,ord_fraction x hn (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn),h0]
 rcases hpq with h|h
 ·obtain ⟨k,hk⟩:∃k,Q.rootMultiplicity x=k*4+1:=⟨Q.rootMultiplicity x/4,by omega⟩
  obtain ⟨U,hu⟩:=pow_rootMultiplicity_dvd Q x
  rw[hk,pow_succ,pow_mul,mul_assoc] at hu
  have hd:(X-C x)^(k*4)∣hasseRNum J E P Q:=by
   rw[hu,pow_mul]
   refine ⟨hasseRNum J E P ((X-C x)*U),?_⟩
   unfold hasseRNum hasseT hasseW
   have hp:(((X-C x)^k)^4).derivative=0:=by
    rw[←hasseDeriv_one];exact hasseDeriv_pow_two_pow_of_not_dvd 2 1 (by decide) _
   simp only[derivative_mul,hp,zero_mul,zero_add,split4]
   ring
  have:= (le_rootMultiplicity_iff hn).mpr hd
  rw[abs_of_nonpos (by omega)];omega
 ·obtain ⟨k,hk⟩:∃k,P.rootMultiplicity x=k*4+3:=⟨P.rootMultiplicity x/4,by omega⟩
  obtain ⟨U,hu⟩:=pow_rootMultiplicity_dvd P x
  rw[hk,pow_add,pow_mul,mul_assoc] at hu
  have hd:(X-C x)^(k*4*2+5)∣hasseRNum J E P Q:=by
   rw[hu,pow_add,pow_mul,pow_mul]
   have hh:=mul_dvd_mul (dvd_refl ((((X-C x)^k)^4)^2)) (p3 x J E U Q)
   apply dvd_trans hh
   apply dvd_of_eq
   unfold hasseRNum hasseT hasseW
   have hp:(((X-C x)^k)^4).derivative=0:=by
    rw[←hasseDeriv_one];exact hasseDeriv_pow_two_pow_of_not_dvd 2 1 (by decide) _
   simp only[derivative_mul,hp,zero_mul,zero_add,split4]
   ring
  have:= (le_rootMultiplicity_iff hn).mpr hd
  rw[abs_of_nonneg (by omega)];omega
end ProximityPrize.SubmissionBinaryLower.T60
