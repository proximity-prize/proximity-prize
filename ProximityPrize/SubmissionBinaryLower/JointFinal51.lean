import ProximityPrize.SubmissionBinaryLower.JointMinor51
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6444Field ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
noncomputable section
private theorem row51 (p q:K[X]) (d:q.natDegree≤128) (n i:ℕ)
    (a:0< i) (b:i<128):
    (p^128*q).coeff (128*n+i)=(p^128).coeff (128*n)*q.coeff i:=by
  rw [coeff_mul,Finset.sum_eq_single (128*n,i)]
  · rintro ⟨u,v⟩ mem ne
    have sum:u+v=128*n+i:=Finset.mem_antidiagonal.mp mem
    change (p^128).coeff u*q.coeff v=0
    by_cases high:128<v
    · rw [coeff_eq_zero_of_natDegree_lt (d.trans_lt high),mul_zero]
    have k:¬2^7∣u:=by
      rintro ⟨r,hr⟩
      exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))
    rw [show (p^128).coeff u=0 from pure_coeff p 7 u k,zero_mul]
  · exact fun bad=>False.elim (bad (Finset.mem_antidiagonal.mpr rfl))

private theorem far51 (F:Fin 3→K[X]) (bd:(hat51 5 F).natDegree≤146):
    (F 1).natDegree=0 ∧ (F 2).natDegree=0 ∧ (F 0).natDegree≤1:=by
  have dl:(lo51 5).natDegree=64:=(deg51 (j:=5) (.inl rfl)).2.2
  have ds:((lo51 5)^2).natDegree=128:=by rw [natDegree_pow,dl]
  change ((F 0)^128+(F 1)^128*lo51 5+(F 2)^128*lo51 5^2).natDegree≤146 at bd
  have all (n:ℕ) (hn:0<n):
      ((F 1)^128).coeff (128*n)=0 ∧ ((F 2)^128).coeff (128*n)=0:=by
    apply minorLL51 (j:=5) (.inl rfl)
    intro i a b
    have lt:32≤(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) a
    have up:(2:ℕ)^i≤64:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) b
    have eq:=coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt bd (by omega : 146<128*n+2^i))
    rw [coeff_add,coeff_add,show ((F 0)^128).coeff (128*n+2^i)=0 from
      pure_coeff _ 7 _ (by omega),zero_add,row51 _ _ (by omega) n _ (by omega) (by omega),
      row51 _ _ ds.le n _ (by omega) (by omega)] at eq
    exact eq
  have zero (q:K[X]) (h:∀n:ℕ,0<n→(q^128).coeff (128*n)=0):q.natDegree=0:=by
    by_contra! neq
    have qn:q≠0:=by intro eq;rw [eq,natDegree_zero] at neq;contradiction
    have ne:(q^128).coeff (q^128).natDegree≠0:=leadingCoeff_ne_zero.mpr (pow_ne_zero _ qn)
    rw [natDegree_pow] at ne
    exact ne (h _ (Nat.pos_of_ne_zero neq))
  have a:=zero (F 1) fun n hn=>(all n hn).1
  have b:=zero (F 2) fun n hn=>(all n hn).2
  refine ⟨a,b,?_⟩
  have trim (q r:K[X]) (d:(q+r).natDegree≤146) (e:r.natDegree≤146):q.natDegree≤146:=by
    simpa using (natDegree_sub_le (q+r) r).trans (max_le d e)
  have low:=trim _ _ (trim _ _ bd (natDegree_mul_le.trans (by rw [natDegree_pow,b,ds];decide)))
    (natDegree_mul_le.trans (by rw [natDegree_pow,a,dl];decide))
  rw [natDegree_pow] at low
  omega

private theorem last51 (p q:K[X]) (b c g e w:K) (d:q.natDegree≤1)
    (nz:g*e^2≠0) (wn:w≠0)
    (rel:q*C (e^2)+C (b*e)*p+C c*p^2=C (g*e^2)*upper51 5)
    (fg:q^128+C (b^128)*lo51 5+C (c^128)*lo51 5^2=
      C (e*w)*lower51 5+C w*p):False:=by
  have sq:=congrArg (fun u:K[X]=>u^2) fg
  change (_+_)^2=(_+_)^2 at sq
  have frob (a b:K[X]):(a+b)^2=a^2+b^2:=add_pow_char_pow a b 2 1
  rw [frob,frob,frob,mul_pow,mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,
    ←map_pow,←map_pow,←map_pow,←map_pow] at sq
  have out:-(w^2*(g*e^2))=0:=by
    apply minorSix51 _ (-(b*e*w*(e*w))) (-(c*(e*w)^2))
      (b*e*w*b^128) (b*e*w*c^128+c*(b^128)^2) (c*(c^128)^2)
    intro i a t
    have lo:2≤(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) a
    have up:(2:ℕ)^i≤64:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) t
    have h:=congrArg (fun u:K[X]=>u.coeff (2^i)) rel
    have hr:=congrArg (fun u:K[X]=>u.coeff (2^i)) fg
    have hs:=congrArg (fun u:K[X]=>u.coeff (2^i)) sq
    have dq:(q*C (e^2)).natDegree≤1:=natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact d)
    simp only [coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (dq.trans_lt (by omega:1<2^i)),
      show (q^128).coeff (2^i)=0 from pure_coeff _ 7 _ (by omega),
      show (q^(128*2)).coeff (2^i)=0 from pure_coeff _ 8 _ (by omega)] at h hr hs
    linear_combination w^2*h + b*e*w*hr + c*hs
  exact (mul_ne_zero (pow_ne_zero 2 wn) nz) (neg_eq_zero.mp out)

theorem finalG51
    {S:Source K} {p:K[X]} (f:Frame S (2^(5+2)) (524288/2^5) (hi51 5) (lo51 5) p)
    (F G:Fin 3→K[X]) (rel:sub51 F p S.e=upper51 5*sub51 G p S.e)
    (gn:sub51 G p S.e≠0) (bd:max S.e.natDegree p.natDegree≤limit51 5)
    (W:K[X]) (wn:W≠0)
    (fg:hat51 5 F=(lower51 5*S.e+p)*W) (gg:hat51 5 G=S.e*W)
    (cases51: ((∀i,(F i).natDegree≤2) ∧ (G 0).natDegree≤1 ∧
       (G 1).natDegree=0 ∧ (G 2).natDegree=0 ∧ W.natDegree≤12 ∧
       2*max p.natDegree S.e.natDegree≤(upper51 5).natDegree+6) ∨
       ((F 0).natDegree≤1 ∧ (F 1).natDegree≤1 ∧ F 2=0 ∧
        (G 0).natDegree≤1 ∧ (G 1).natDegree=0 ∧ G 2=0 ∧ W.natDegree≤4))
    (h1:G 1=0) (h2:G 2=0) (h0:(G 0).natDegree=0) : False:=by
  obtain ⟨g,hg⟩:=natDegree_eq_zero.mp h0
  have ge:S.e.natDegree+W.natDegree=0:=by
    rw [←natDegree_mul f.en wn,←gg]
    simp [hat51,h1,h2,h0,natDegree_pow]
  obtain ⟨e,he⟩:=natDegree_eq_zero.mp (show S.e.natDegree=0 by omega)
  obtain ⟨w,hw⟩:=natDegree_eq_zero.mp (show W.natDegree=0 by omega)
  have nn:w≠0:=by intro eq;apply wn;rw [←hw,eq,map_zero]
  have dd:(lower51 5).natDegree≤64:=(deg51 (j:=5) (.inl rfl)).2.1
  change max S.e.natDegree p.natDegree≤146 at bd
  have deg:(hat51 5 F).natDegree≤146:=by
    rw [fg]
    have d1:(lower51 5*S.e).natDegree≤146:=natDegree_mul_le.trans (by omega)
    have d2:(lower51 5*S.e+p).natDegree≤146:=(natDegree_add_le _ _).trans (max_le d1 (by omega))
    exact natDegree_mul_le.trans (by omega)
  obtain ⟨one,two,low⟩:=far51 F deg
  obtain ⟨b,hb⟩:=natDegree_eq_zero.mp one
  obtain ⟨c,hc⟩:=natDegree_eq_zero.mp two
  have gu:sub51 G p S.e=C (g*e^2):=by
    rw [sub51,h1,h2,←hg,←he,map_mul,map_pow]
    ring
  have nz:g*e^2≠0:=by intro z;apply gn;rw [gu,z,map_zero]
  apply last51 p (F 0) b c g e w low nz nn
  · rw [gu,sub51,←hb,←hc,←he] at rel
    rw [map_pow,map_mul,show C b*C e*p=C b*p*C e by ring,rel,mul_comm]
  · change (F 0)^128+(F 1)^128*lo51 5+(F 2)^128*lo51 5^2=(lower51 5*S.e+p)*W at fg
    rw [←hb,←hc,←he,←hw] at fg
    rw [map_pow,map_pow,fg,map_mul]
    ring

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
