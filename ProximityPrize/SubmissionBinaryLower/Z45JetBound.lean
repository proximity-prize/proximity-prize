import ProximityPrize.SubmissionBinaryLower.GroupOfZ45Jet
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
theorem der_order48 (p:F[X]) (x:F) (hp':p.derivative≠0):
    p.rootMultiplicity x - 1≤p.derivative.rootMultiplicity x:=by
  set k:=p.rootMultiplicity x with hk
  by_cases h0:k=0
  · omega
  · have hdvd:(Polynomial.X - Polynomial.C x)^k ∣ p:=hk ▸ pow_rootMultiplicity_dvd p x
    rcases hdvd with ⟨q,hq⟩
    have hpow:(Polynomial.X - Polynomial.C x)^k=(Polynomial.X - Polynomial.C x)^(k - 1)*(Polynomial.X - Polynomial.C x):=by
      conv_lhs=> rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),pow_succ]
    have hderiv:(Polynomial.X - Polynomial.C x)^(k - 1) ∣ p.derivative:=by
      rw [hq,derivative_mul,derivative_pow]
      refine dvd_add ?_ ?_
      · refine ⟨C (k:F)*(Polynomial.X - Polynomial.C x).derivative*q, ?_⟩
        ring
      · rw [hpow]
        exact ⟨(Polynomial.X - Polynomial.C x)*q.derivative,by ring⟩
    exact (Polynomial.le_rootMultiplicity_iff hp').mpr hderiv
theorem twice_der47 (P:F[X]):P.derivative.derivative=0:=by
  have hddP:P.derivative.derivative=0:=by
    ext n
    rw [Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.coeff_zero]
    have hmul:((n:F)+1)*((n:F)+1+1)=0:=by
      have h2F:(2:F)=0:=CharTwo.two_eq_zero
      by_cases hev:n % 2=0
      · have:((n+2:ℕ):F)=0:=by
          have hdiv:n+2=2*((n+2)/2):=by omega
          calc ((n+2:ℕ):F)=((2*((n+2)/2):ℕ):F):=congrArg Nat.cast hdiv
            _=(2:F)*(((n+2)/2:ℕ):F):=by push_cast;rfl
            _=0:=by rw [h2F,zero_mul]
        have hrew:(n:F)+1+1=((n+2:ℕ):F):=by push_cast;ring
        rw [hrew,this,mul_zero]
      · have:((n+1:ℕ):F)=0:=by
          have hdiv:n+1=2*((n+1)/2):=by omega
          calc ((n+1:ℕ):F)=((2*((n+1)/2):ℕ):F):=congrArg Nat.cast hdiv
            _=(2:F)*(((n+1)/2:ℕ):F):=by push_cast;rfl
            _=0:=by rw [h2F,zero_mul]
        have hrew:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
        rw [hrew,this,zero_mul]
    calc P.coeff (n+1+1)*(((n+1:ℕ):F)+1)*((n:F)+1)
        = P.coeff (n+1+1)*(((n:F)+1)*((n:F)+1+1)):=by push_cast;ring
      _=0:=by rw [hmul,mul_zero]
  exact hddP
theorem finish_jet [IsAlgClosed F] (η:BF64 →+* F) (M B J D:F[X]) (μ:F)
    (eq:M=linear η low5+(linear η high5)^(2^7))
    (deg:M.natDegree=2097152) (jn:J≠0) (mn:M≠0) (nn:μ≠0)
    (h:ℕ) (s exc:Finset F) (dn:D≠0)
    (bd:B.natDegree≤ s.card+h)
    (small:s.card+h ≤200000)
    (id:J=M*D+C μ*B) (zero: ∀ i,i < 7→hasseD (2^i) J D=0)
    (sep:Disjoint s exc)
    (nodes:∀ x∈s∪exc,M.eval x=0 ∧ B.eval x=0)
    (order:∀ x∈s,J.rootMultiplicity x % 4=0):
    2*s.card+exc.card≤18600+h:=by
  obtain ⟨S,p,g,f,gn,hj,hd,dy⟩:=make_jet η M B J D μ eq deg dn jn mn nn (bd.trans small) id zero
  let R:=(s∪exc).filter fun x=>S.J.eval x=0
  have joint:Joint S R:=by
    intro y hy
    obtain ⟨mem,j0⟩:=Finset.mem_filter.mp hy
    have m:=(nodes y mem).1
    have en:S.e.eval y≠0:=by
      intro e0
      obtain ⟨u,v,w⟩:=f.red
      have t:=congrArg (eval y) w
      simp only [eval_add,eval_mul,j0,e0,mul_zero,zero_mul,add_zero,eval_one] at t
      exact zero_ne_one t
    have hs:S.U=M*S.e^(2^7)+S.J^(2^7):=by
      rw [eq,f.ej,f.eu,f.len,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_pow]
      linear_combination -((linear η high5)^(2^7)*S.e^(2^7))*CharTwo.two_eq_zero (R:=F[X])
    exact ⟨j0,by rw [hs,eval_add,eval_mul,eval_pow,eval_pow,m,j0,zero_mul,
      zero_pow (by decide:(2:ℕ)^7≠0),add_zero],en⟩
  have pt (x:F) (hx:x∈s∪exc):
      (if x∈s then 3 else 1) ≤ (if x∈R then 3 else 0)+g.rootMultiplicity x:=by
    by_cases hr:x∈R
    · rw [ite_eq_left hr]
      split <;> omega
    have nz:S.J.eval x≠0:=fun z=>hr (Finset.mem_filter.mpr ⟨hx,z⟩)
    obtain ⟨m,b⟩:=nodes x hx
    have pos:0<J.rootMultiplicity x:=by
      apply (rootMultiplicity_pos jn).mpr
      change J.eval x=0
      rw [id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
    have rm:J.rootMultiplicity x=g.rootMultiplicity x:=by
      rw [hj,rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ f.jn)),
        rootMultiplicity_eq_zero (show (S.J^(2^7)).eval x≠0 by rw [eval_pow];exact pow_ne_zero _ nz),
        add_zero]
    rw [ite_eq_right hr]
    split
    · rename_i hs
      have:=order x hs
      omega
    · omega
  have cost:=Finset.sum_le_sum pt
  have bill:(∑ x∈s∪exc,if x∈s then (3:ℕ) else 1)=s.card*3+exc.card:=by
    rw [Finset.sum_union sep]
    have no:∀ x∈exc,x∉s:=fun x hx h=>Finset.disjoint_left.mp sep h hx
    have one:(∑ x∈exc,if x∈s then (3:ℕ) else 1)=∑ _x∈exc,(1:ℕ):=
      Finset.sum_congr rfl fun x hx=>ite_eq_right (no x hx)
    have three:(∑ x∈s,if x∈s then (3:ℕ) else 1)=∑ _x∈s,(3:ℕ):=
      Finset.sum_congr rfl fun x hx=>ite_eq_left hx
    rw [one,three,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,mul_one]
  have hits:(∑ x∈s∪exc,if x∈R then (3:ℕ) else 0)=R.card*3:=by
    have eqR:(s∪exc).filter (fun x=>x∈R)=R:=
      by
        ext x
        exact Finset.mem_filter.trans ⟨And.right,fun hx=>⟨(Finset.mem_filter.mp hx).1,hx⟩⟩
    rw [← Finset.sum_filter,eqR,Finset.sum_const,smul_eq_mul]
  rw [bill,Finset.sum_add_distrib,hits] at cost
  have total:=sum_multiplicities_le_degree g (s∪exc)
  have high:=finish_joint f joint
  omega
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
