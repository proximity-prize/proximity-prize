import ProximityPrize.SubmissionLower.ClaimBasis19
import ProximityPrize.SubmissionLower.SpirePass19
import ProximityPrize.SubmissionLower.MicroPairs18
import ProximityPrize.SubmissionLower.FieldPairs18
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Hexa18
open Triad18 Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
  [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
def Pure19(P:Biv k):Prop:=Squarefree P∧2≤P.natDegree ∧
  ∀Q:Biv k,Q∣P→Irreducible Q→2≤Q.natDegree
theorem Pure19.ne_zero(hp:Pure19 P):P≠0:=hp.1.ne_zero
theorem Pure19.two(hp:Pure19 P):2≤P.natDegree:=hp.2.1
end Aster71.Disc18.Hexa18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Hexa18
open Triad18 Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
  [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
namespace Pure19
theorem primitive(hp:Pure19 P):P.IsPrimitive:=by
 apply isPrimitive_iff_isUnit_of_C_dvd.mpr
 intro x hx
 by_contra h
 have h₀:(C x:Biv k)≠0:=ne_zero_of_dvd_ne_zero hp.ne_zero hx
 obtain⟨q,hq,hdiv⟩:=WfDvdMonoid.exists_irreducible_factor (isUnit_C.not.mpr h) h₀
 have hh:=hp.2.2 q (hdiv.trans hx) hq
 have he:=natDegree_le_of_dvd hdiv h₀
 rw[natDegree_C] at he
 omega
theorem extreme(hp:Pure19 P)(α β:k):
  level α β 4 P≤P.natDegree ∧
   (level α β 4 P=P.natDegree→ rootMultiplicity α P.leadingCoeff=0):=by
 have hn:∃i, ¬ (Polynomial.X-C α)∣(taylor (C β) P).coeff i:=by
  by_contra! h
  obtain⟨R,hR⟩:=(C_dvd_iff_dvd_coeff ..).mpr h
  have hx:C (Polynomial.X-C α)∣P:=by
   refine⟨taylor (-C β) R,?_⟩
   have ht:=congrArg (taylor (-C β)) hR
   rwa[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
  have hh:=natDegree_eq_zero_of_isUnit ((isPrimitive_iff_isUnit_of_C_dvd.mp hp.primitive) _ hx)
  rw[natDegree_X_sub_C] at hh
  omega
 obtain⟨i,hi⟩:=hn
 have he:(taylor (C β) P).coeff i≠0:=fun h=>hi (by rw[h];exact dvd_zero _)
 have hl:i≤P.natDegree:=by
  rw[←natDegree_taylor P (C β)]
  exact le_of_not_gt (fun h=>he (coeff_eq_zero_of_natDegree_lt h))
 have hz:rootMultiplicity α ((taylor (C β) P).coeff i)=0:=by
  by_contra! hn
  have hh:=(le_rootMultiplicity_iff (a:=α) (n:=1) he).mp (by omega)
  rw[pow_one] at hh
  exact hi hh
 have hv:=level_le he α 4
 refine⟨by omega,fun h=> ?_⟩
 have hq:(taylor (C β) P).coeff i=P.leadingCoeff:=by
  rw[show i=P.natDegree by omega,←natDegree_taylor P (C β),coeff_natDegree,leadingCoeff_taylor]
 rwa[hq] at hz
theorem cap(hp:Pure19 P)(α β:k):level α β 4 P≤P.natDegree:=
 (hp.extreme α β).1
theorem root_clear(hp:Pure19 P)(α β:k):
  level α β 4 P=P.natDegree→ rootMultiplicity α P.leadingCoeff=0:=
 (hp.extreme α β).2
include K in
theorem factors(hp:Pure19 P)(h:Q∣P):
  (∀x:K,eval x (Q.map φ)≠0) ∧
  (P.natDegree<2130706433→(Q.map φ).Separable):=by
 induction Q using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact(hp.ne_zero (zero_dvd_iff.mp h)).elim
 | unit u hu=>
  have hv:IsUnit (u.map φ):=hu.map (Polynomial.mapRingHom φ)
  refine⟨fun x=>(hv.map (Polynomial.evalRingHom x)).ne_zero,fun _=> ?_⟩
  obtain⟨v,he⟩:=hv.exists_left_inv
  exact(Polynomial.separable_def _).mpr ⟨v,0,by rw[zero_mul,add_zero,he]⟩
 | mul R S _ hS ih=>
  have hd:S∣P:=(dvd_mul_right ..).trans h
  have hv:=hp.2.2 _ hd hS
  have hs:=prim hS (by omega)
  have hm:=(hs.irreducible_iff_irreducible_map_fraction_map (K:=K)).mp hS
  have hi:Function.Injective φ:=IsFractionRing.injective _ _
  obtain⟨nr,reg⟩:=ih ((dvd_mul_left ..).trans h)
  rw[Polynomial.map_mul]
  constructor
  · intro x
    rw[eval_mul]
    apply mul_ne_zero _ (nr x)
    intro hz
    have hr:=roots_eq_zero_of_irreducible_of_natDegree_ne_one hm (by
     rw[natDegree_map_eq_of_injective hi];omega)
    have hh:=(mem_roots hm.ne_zero).mpr hz
    rw[hr] at hh
    exact(Multiset.notMem_zero _ hh)
  intro hu
  have hx:=Aster71.Pool.derivative_regular hm (by
   rw[natDegree_map_eq_of_injective hi]
   exact(natDegree_le_of_dvd hd hp.ne_zero).trans_lt hu)
  refine((Polynomial.separable_def _).mpr hx).mul (reg hu) (hm.coprime_iff_not_dvd.mpr ?_)
  intro hm'
  have hsr:S∣R:=hs.dvd_of_fraction_map_dvd_fraction_map hm'
  exact hS.not_isUnit (hp.1 _ ((mul_dvd_mul_left S hsr).trans h))
include K in
theorem no_eval(hp:Pure19 P)(x:K):eval x (P.map φ)≠0:=
 (hp.factors K dvd_rfl).1 x
include K in
theorem resultant_ne(hp:Pure19 P)(hu:P.natDegree<2130706433):
  res P P.natDegree≠0:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hn:P.map φ≠0:=by
  intro hz
  exact hp.no_eval K 0 (by rw[hz,eval_zero])
 have hc:=(Polynomial.separable_def _).mp ((hp.factors K dvd_rfl).2 hu)
 intro he
 have hx:=Aster71.Pool.resultant_long hn (natDegree_derivative_le _) hc
 rw[derivative_map,natDegree_map_eq_of_injective hi,resultant_map_map] at hx
 exact hx (by unfold res at he;rw[he,map_zero])
end Pure19
end Aster71.Disc18.Hexa18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Hexa18
open Triad18 Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d D e i j x y q t s z:ℕ}
 {P:Biv k}{α β:k}
namespace Pure19
theorem full_dvd(hp:Pure19 P)(hd:0<P.natDegree)(α β:k):
  (Polynomial.X-C α)^(load α β P+rootMultiplicity α P.leadingCoeff)∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let q:=mid α β P
 let t:=level α β 3 P
 let s:=narrow α β P
 let z:=level α β 4 P
 let a:=4*x-s
 let b:=3*s-4*q
 let c:=2*q-3*y
 let f:=3*y-2*t
 let g:=4*t-3*z
 have hv:x+y≤q∧q≤3*x∧q≤2*y:=mid_shape hp.ne_zero α β
 have hs:x≤y∧y≤2*x:=level_shape hp.ne_zero α β
 have hk:x+q≤s∧s≤4*x∧s+y≤2*q∧y≤t∧q+t≤3*y∧t≤z∧z+y≤2*t:=
  shape hp.ne_zero α β
 have hz:z≤d:=hp.cap α β
 have ha:a+s=4*x:=by unfold a;omega
 have hb:b+4*q=3*s:=by unfold b;omega
 have hc:c+3*y=2*q:=by unfold c;omega
 have hf:f+2*t=3*y:=by unfold f;omega
 have hg:g+3*z=4*t:=by unfold g;omega
 have step (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   mix (a-i) (b-i) (c-i) (f-i) (g-i) (z-i)
    ≤12*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have:=level_le h α 1
  have:=level_le h α 2
  have:=mid_le h α
  have:=narrow_le h α
  have:=level_le h α 3
  have:=level_le h α 4
  apply trimmed<;>omega
 let U i:=mix (row d a i) (row d b i) (row d c i) (row d f i) (row d g i) (row d z i)
 let V j:=mix (col d a j) (col d b j) (col d c j) (col d f j) (col d g j) (col d z j)
 let A:=sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1)
 have ordinary (i j) (hn:A i j≠0):
   U i≤V j+12*rootMultiplicity α (A i j):=by
  unfold A sylvester at hn ⊢
  rw[Matrix.of_apply] at hn ⊢
  unfold U V row col
  induction j using Fin.addCases with
  | left j=>
   simp only[Fin.addCases_left] at hn ⊢
   split at hn
   next hj=>
    rw[if_pos hj]
    rw[coeff_derivative] at hn ⊢
    have h:=step _ (left_ne_zero_of_mul hn)
    have ht:=(le_rootMultiplicity_iff hn).mpr
     (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd _ α) _)
    have hw:=mix_steps a b c f g z 1 i.val j.val hj.1 h
    simp only[Nat.add_sub_cancel] at hw
    exact hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)
   exact(hn rfl).elim
  | right j=>
   simp only[Fin.addCases_right] at hn ⊢
   split at hn
   next hj=>
    rw[if_pos hj]
    exact mix_steps a b c f g z 0 i.val j.val hj.1 (step _ hn)
   exact(hn rfl).elim
 let w (i:Fin (d+(d-1))):=if i=lastRow hd then 12*rootMultiplicity α P.leadingCoeff else 0
 rw[←Scalar7109.Discs.move (P:=P) rfl (C β)]
 refine order_twelve (A:=A) (fun i=>U i+w i) V ?_ ?_
 · intro i j hn
   have ho:=ordinary i j hn
   unfold w
   split
   next hi=>
    subst i
    by_cases he:z=d
    · rw[hp.root_clear α β he,mul_zero,add_zero]
      exact ho
    have hu:U (lastRow hd)=0:=
     mix_last a b c f g z hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hm:(taylor (C β) P).natDegree=d:=natDegree_taylor ..
    have ht:=topdiv hm hd j
    rw[leadingCoeff_taylor] at ht
    have he':=(le_rootMultiplicity_iff (a:=α) hn).mpr ((pow_rootMultiplicity_dvd ..).trans ht)
    rw[hu,zero_add]
    exact(Nat.mul_le_mul_left _ he').trans (Nat.le_add_left ..)
   rw[add_zero]
   exact ho
 have ht: ∑i,w i=12*rootMultiplicity α P.leadingCoeff:=by simp[w]
 conv_rhs=>rw[sum_add_distrib,ht]
 unfold U V mix
 simp only[sum_add_distrib,←mul_sum]
 rw[slope (by omega:a≤d),slope (by omega:b≤d),slope (by omega:c≤d),
  slope (by omega:f≤d),slope (by omega:g≤d),slope hz]
 have he:3*(a*(a-1))+b*(b-1)+2*(c*(c-1))+2*(f*(f-1))+g*(g-1)+3*(z*(z-1))=
   12*load α β P:=full_identity hs.1 hv.1 hv.2.1 hv.2.2 hk.1 hk.2.1 hk.2.2.1
  hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2 a b c f g z rfl rfl rfl rfl rfl rfl
 omega
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
include K in
theorem six_bound(hi:Function.Injective pin)(hp:Pure19 P)
  (hu:P.natDegree<2130706433)
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,load (pin i) (msg i) P)≤D*P.natDegree*(P.natDegree-1)+(2*P.natDegree-2)*e:=by
 have hn:=hp.resultant_ne K hu
 have hd:0<P.natDegree:=lt_of_lt_of_le (by decide:0<2) hp.two
 have h:=lc_cost hp.ne_zero rfl hd he
 obtain⟨G,hG⟩:=lc_dvd P hd
 rw[hG] at hn h
 rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
 have hw (i:ι):load (pin i) (msg i) P≤rootMultiplicity (pin i) G:=by
  have hh:=full_dvd hp hd (pin i) (msg i)
  rw[hG] at hh
  have hs:=(le_rootMultiplicity_iff hn).mpr hh
  rw[rootMultiplicity_mul hn] at hs
  omega
 exact(sum_le_sum (s:=univ) (fun i _=>hw i)).trans
  ((Scalar7109.Discs.total hi (right_ne_zero_of_mul hn)).trans (by omega))
end Pure19
end Aster71.Disc18.Hexa18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Hexa18
open Triad18 Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
  [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
namespace Pure19
variable{D e f:ℕ}{α β:k}
theorem tip_zero(hp:Pure19 P)(h:level α β 4 P=P.natDegree):
  Polynomial.X-C α∣tip P-C β*heel P:=by
 have hd:=hp.two
 have he:(Polynomial.X-C α)^1∣(taylor (C β) P).coeff (P.natDegree-1):=by
  by_cases hq:(taylor (C β) P).coeff (P.natDegree-1)=0
  · rw[hq];exact dvd_zero _
  have hz:=level_le hq α 4
  exact(le_rootMultiplicity_iff hq).mp (by omega)
 rw[tr_eq (by omega),pow_one] at he
 rw[show tip P-C β*heel P= -tr P (C β) by unfold tip tr heel;ring]
 exact dvd_neg.mpr he
theorem tip_bounds(he:height D P=D*P.natDegree+e):
  (tip P).natDegree≤D+e∧(heel P).natDegree≤e:=by
 have hh:=height_le.mp he.le
 constructor
 · rw[tip,natDegree_neg]
   by_cases hn:P.coeff (P.natDegree-1)=0
   · rw[hn,natDegree_zero];omega
   have ht:=hh _ hn
   rw[Nat.mul_sub,mul_one] at ht
   omega
 · by_cases hn:P.leadingCoeff=0
   · rw[heel,hn,mul_zero,natDegree_zero];omega
   have hz:=hh P.natDegree (by rwa[coeff_natDegree])
   rw[coeff_natDegree] at hz
   rw[heel]
   apply natDegree_mul_le.trans
   rw[natDegree_natCast]
   omega
/-- Evaluation with the denominators cleared, keeping the tested polynomial's entire degree. -/
def weave(Q:Biv k)(a b:Polynomial k):=
 ∑i∈range (Q.natDegree+1),Q.coeff i*a^i*b^(Q.natDegree-i)
include K in
theorem weave_eval{a b:Polynomial k}(hb:φ b≠0):
  φ (weave Q a b)=eval (φ a/φ b) (Q.map φ)*(φ b)^Q.natDegree:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 rw[weave,map_sum,eval_eq_sum_range,natDegree_map_eq_of_injective hi,sum_mul]
 apply sum_congr rfl
 intro i hi'
 rw[coeff_map,map_mul,map_mul,map_pow,map_pow,div_pow]
 have ht:Q.natDegree=i+(Q.natDegree-i):=by have:=mem_range.mp hi';omega
 conv_rhs=>rhs;rw[ht,pow_add]
 field_simp
include K in
theorem weave_shift{a b:Polynomial k}(hb:φ b≠0)(v:Polynomial k):
  weave Q a b=weave (taylor v Q) (a-v*b) b:=by
 apply(IsFractionRing.injective (Polynomial k) K)
 rw[weave_eval K hb,weave_eval K hb,natDegree_taylor,map_taylor,taylor_eval,map_sub,map_mul]
 rw[show(φ a-φ v*φ b)/φ b+φ v=φ a/φ b by field_simp;ring]
theorem weave_degree(he:height D P=D*P.natDegree+e)(hf:height D Q=D*Q.natDegree+f):
  (weave Q (tip P) (heel P)).natDegree≤Q.natDegree*(D+e)+f:=by
 obtain⟨ht,hh⟩:=tip_bounds he
 apply natDegree_sum_le_of_forall_le
 intro i hi
 have hi':i≤Q.natDegree:=Nat.le_of_lt_succ (mem_range.mp hi)
 by_cases hn:Q.coeff i=0
 · simp[hn]
 have hw:=height_le.mp hf.le i hn
 refine natDegree_mul_le.trans ?_
 refine(Nat.add_le_add_right natDegree_mul_le _).trans ?_
 rw[natDegree_pow,natDegree_pow]
 have hx:=Nat.mul_le_mul_left i ht
 have hy:=Nat.mul_le_mul_left (Q.natDegree-i) hh
 have hz:i*e+(Q.natDegree-i)*e=Q.natDegree*e:=by
  rw[←Nat.add_mul,Nat.add_sub_of_le hi']
 rw[mul_add,mul_comm i D] at hx
 rw[mul_add,mul_comm Q.natDegree D]
 omega
include K in
theorem weave_nonzero(hp:Pure19 P)(hq:Pure19 Q)(hu:P.natDegree<2130706433):
  weave Q (tip P) (heel P)≠0:=by
 have hn:=heel_ne K hp.ne_zero (lt_of_lt_of_le (by decide) hp.two) hu
 intro hz
 have he:=weave_eval (Q:=Q) (a:=tip P) K hn
 rw[hz,map_zero] at he
 exact(mul_ne_zero (hq.no_eval K _) (pow_ne_zero _ hn)) he.symm
include K in
theorem weave_dvd(hp:Pure19 P)(hu:P.natDegree<2130706433)
  (h:level α β 4 P=P.natDegree):
  (Polynomial.X-C α)^level α β 1 Q∣weave Q (tip P) (heel P):=by
 have hn:=heel_ne K hp.ne_zero (lt_of_lt_of_le (by decide) hp.two) hu
 rw[weave_shift K hn (C β)]
 apply dvd_sum
 intro i _
 apply dvd_mul_of_dvd_left
 have h₁:(Polynomial.X-C α)^(level α β 1 Q-i)∣(taylor (C β) Q).coeff i:=
  level_dvd (Nat.zero_le _) le_rfl (by omega)
 refine(pow_dvd_pow _ (show level α β 1 Q≤level α β 1 Q-i+i by omega)).trans ?_
 rw[pow_add]
 exact mul_dvd_mul h₁ (pow_dvd_pow_of_dvd (hp.tip_zero h) _)
include K in
theorem across(hi:Function.Injective pin)(hp:Pure19 P)(hq:Pure19 Q)
  (hu:P.natDegree<2130706433){D e f:ℕ}
  (he:height D P=D*P.natDegree+e)(hf:height D Q=D*Q.natDegree+f)(msg:ι→k):
  (∑i,if level (pin i) (msg i) 4 P=P.natDegree then level (pin i) (msg i) 1 Q else 0) ≤
   Q.natDegree*(D+e)+f:=by
 have hn:=hp.weave_nonzero K hq hu
 apply le_trans _ ((Scalar7109.Discs.total hi hn).trans (weave_degree he hf))
 apply sum_le_sum
 intro i _
 split
 next h=>exact(le_rootMultiplicity_iff hn).mpr (hp.weave_dvd K hu h)
 exact Nat.zero_le _
end Pure19
end Aster71.Disc18.Hexa18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Hexa18
open Triad18 Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
  [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
namespace Pure19
include K in
theorem center_ne(hp:Pure19 P)(hu:P.natDegree<2130706433):
  centered P (tip P)≠0:=by
 have hn:=heel_ne K hp.ne_zero (lt_of_lt_of_le (by decide) hp.two) hu
 intro hz
 have he:=centered_eval K hn (tip P)
 rw[hz,map_zero,zero_mul] at he
 exact(mul_ne_zero (hp.no_eval K _) (pow_ne_zero _ hn)) he.symm
include K in
theorem center_dvd(hp:Pure19 P)(hu:P.natDegree<2130706433)(α β:k):
  (Polynomial.X-C α)^centerLoad α β P∣centered P (tip P):=by
 unfold centerLoad
 split
 case isFalse=>rw[pow_zero];exact one_dvd _
 next h=>
  have ht:=hp.tip_zero h
  rw[centered_shift K hp.ne_zero (lt_of_lt_of_le (by decide) hp.two) hu,centered,natDegree_taylor]
  apply dvd_add
  · apply dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    have h₁:(Polynomial.X-C α)^(level α β 1 P-i)∣(taylor (C β) P).coeff i:=
     level_dvd (Nat.zero_le _) le_rfl (by omega)
    exact(pow_dvd_pow _ (by omega:level α β 1 P≤level α β 1 P-i+i)).trans
     (by rw[pow_add];exact mul_dvd_mul (dvd_mul_of_dvd_right h₁ _) (pow_dvd_pow_of_dvd ht _))
  · have hs:=level_shape hp.ne_zero α β
    have hx:=shape hp.ne_zero α β
    exact(pow_dvd_pow _ (show level α β 1 P≤P.natDegree by omega)).trans (pow_dvd_pow_of_dvd ht _)
include K in
theorem center_bound(hi:Function.Injective pin)(hp:Pure19 P)
  (hu:P.natDegree<2130706433){D e:ℕ}
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,centerLoad (pin i) (msg i) P)≤P.natDegree*(D+e):=by
 have hn:=hp.center_ne K hu
 have hs:=sum_le_sum (s:=univ) fun i _=>(le_rootMultiplicity_iff hn).mpr
  (hp.center_dvd K hu (pin i) (msg i))
 exact hs.trans ((Scalar7109.Discs.total hi hn).trans (center_degree hp.two he))
end Pure19
end Aster71.Disc18.Hexa18
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 240000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Rack19
open Aster71.Disc18 Hexa18 Scalar7109.Discs Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}{U V:Finset (Biv k)}
 {L:List (Finset (Biv k))}
def Base(P:Biv k):Prop:=Irreducible P∧2≤P.natDegree∧normalize P=P
def Valid(U:Finset (Biv k)):Prop:= ∀P∈U,Base P
def joint(U:Finset (Biv k)):= ∏P∈U,P
theorem Valid.square(h:Valid U):Squarefree (joint U):=by
 induction U using Finset.induction_on with
 | empty=>simpa[joint] using (squarefree_one:Squarefree (1:Biv k))
 | @insert a U ha ih=>
  have hh:Valid U:=fun P hp=>h P (mem_insert_of_mem hp)
  obtain⟨hp,_,hn⟩:=h a (mem_insert_self ..)
  rw[joint,prod_insert ha,squarefree_mul_iff]
  refine⟨hp.isRelPrime_iff_not_dvd.mpr ?_,hp.squarefree,ih hh⟩
  intro hd
  obtain⟨q,hq,hdq⟩:=(hp.prime.dvd_finsetProd_iff (fun p=>p)).mp hd
  have hr:=hp.associated_of_dvd (hh q hq).1 hdq
  have he:=normalize_eq_normalize hr.dvd hr.symm.dvd
  rw[hn,(hh q hq).2.2] at he
  exact ha (he ▸ hq)
theorem Valid.pure(h:Valid U)(hu:U.Nonempty):Pure19 (joint U):=by
 refine⟨h.square,?_,?_⟩
 · obtain⟨p,hp⟩:=hu
   exact(h p hp).2.1.trans (natDegree_le_of_dvd (dvd_prod_of_mem (fun p=>p) hp)
    h.square.ne_zero)
 · intro q hd hi
   obtain⟨p,hp,hdp⟩:=(hi.prime.dvd_finsetProd_iff (fun p=>p)).mp hd
   exact(h p hp).2.1.trans (natDegree_le_of_dvd
    (hi.associated_of_dvd (h p hp).1 hdp).symm.dvd hi.ne_zero)
structure Chain(L:List (Finset (Biv k))):Prop where
 sets:∀U∈L,Valid U∧U.Nonempty
 order:L.Pairwise (fun U V=>V⊆U)
theorem Chain.empty:Chain ([]:List (Finset (Biv k))):=⟨by simp,by simp⟩
theorem Chain.tail(h:Chain (U :: L)):Chain L:=
 ⟨fun V hv=>h.sets V (List.mem_cons_of_mem _ hv),(List.pairwise_cons.mp h.order).2⟩
theorem Chain.here(h:Chain (U :: L)):Pure19 (joint U):=
 let hh:=h.sets U (List.mem_cons_self ..)
 hh.1.pure hh.2
theorem Chain.step(h:Chain (U :: V :: L))(hne:U≠V):
  ∃R:Biv k,Pure19 R∧joint U=R*joint V:=by
 have hv:V⊆U:=(List.pairwise_cons.mp h.order).1 V (List.mem_cons_self ..)
 have hs:Valid (U \ V):=fun P hp=>
  (h.sets U (List.mem_cons_self ..)).1 P (mem_sdiff.mp hp).1
 have ht:(U \ V).Nonempty:=by
  by_contra he
  apply hne
  exact Subset.antisymm (fun p hp=>by
   by_contra hn
   exact he ⟨p,mem_sdiff.mpr ⟨hp,hn⟩⟩) hv
 exact⟨joint (U \ V),hs.pure ht,(prod_sdiff hv).symm⟩
theorem Chain.grow(h:Chain L)(hp:Base P):
  ∃L':List (Finset (Biv k)),Chain L' ∧
   (L'.map joint).prod=P*(L.map joint).prod ∧
   ∀T:Finset (Biv k),P∈T→(∀U∈L,U⊆T)→ ∀U∈L',U⊆T:=by
 induction L with
 | nil=>
  refine⟨[{P}],⟨?_,by simp⟩,by simp[joint],?_⟩
  · intro setX hx
    obtain rfl:setX={P}:=by simpa using hx
    exact⟨by simpa[Valid] using hp,singleton_nonempty P⟩
  · intro T ht _ U hu
    obtain rfl:U={P}:=by simpa using hu
    exact singleton_subset_iff.mpr ht
 | cons U L ih=>
  have hs:=h.sets U (List.mem_cons_self ..)
  have hsub:=(List.pairwise_cons.mp h.order).1
  by_cases ht:P∈U
  · obtain⟨L',hL,hprod,hkeep⟩:=ih h.tail
    refine⟨U :: L',⟨?_,List.pairwise_cons.mpr ⟨hkeep U ht hsub,hL.order⟩⟩,?_,?_⟩
    · intro setZ hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hs
      · exact hL.sets setZ hz
    · simp only[List.map_cons,List.prod_cons,hprod]
      rw[mul_left_comm]
    · intro T ht' hz J hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hz J (List.mem_cons_self ..)
      · exact hkeep T ht' (fun G hg=>hz G (List.mem_cons_of_mem _ hg)) J hj
  · refine⟨(insert P U) :: L,⟨?_,List.pairwise_cons.mpr ⟨?_,h.tail.order⟩⟩,?_,?_⟩
    · intro setZ hz
      rcases List.mem_cons.mp hz with he|hz
      · subst setZ
        refine⟨?_,insert_nonempty ..⟩
        intro W hw
        rcases mem_insert.mp hw with rfl|hw
        · exact hp
        · exact hs.1 W hw
      · exact h.tail.sets setZ hz
    · intro setZ hz
      exact Subset.trans (hsub setZ hz) (subset_insert ..)
    · simp[joint,prod_insert ht,mul_assoc]
    · intro T hp' hsub' setZ hz
      rcases List.mem_cons.mp hz with he|hz
      · subst setZ
        exact insert_subset hp' (hsub' U (List.mem_cons_self ..))
      · exact hsub' setZ (List.mem_cons_of_mem _ hz)
inductive Simple:Biv k→ Prop where
| scalar {P:Biv k}:P≠0→ P.natDegree=0→ Simple P
| one {P:Biv k}:Irreducible P→ P.natDegree=1→ Simple P
| mul {P Q:Biv k}:Simple P→ Simple Q→ Simple (P*Q)
theorem Simple.ne_zero(h:Simple P):P≠0:=by
 induction h with
 | scalar hn _=>exact hn
 | one hp _=>exact hp.ne_zero
 | mul _ _ ih ij=>exact mul_ne_zero ih ij
theorem split_chain(hp:P≠0):
  ∃(R:Biv k) (L:List (Finset (Biv k))),
   Simple R∧Chain L∧P=R*(L.map joint).prod:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit V hv=>
  exact⟨V,[],.scalar hv.ne_zero (natDegree_eq_zero_of_isUnit hv),.empty,by simp⟩
 | mul F p hf hi ih=>
  obtain⟨R,L,hr,hl,rfl⟩:=ih hf
  by_cases hd:2≤p.natDegree
  · have hn:=(associated_normalize p).irreducible hi
    have hh:2≤(normalize p).natDegree:=
     hd.trans (natDegree_le_of_dvd (associated_normalize p).dvd hn.ne_zero)
    obtain⟨L',hl',he,_⟩:=hl.grow (P:=normalize p) ⟨hn,hh,normalize_idem _⟩
    obtain⟨u,hu⟩:=normalize_associated p
    refine⟨u.val*R,L',.mul (.scalar u.isUnit.ne_zero (natDegree_eq_zero_of_isUnit u.isUnit))
     hr,hl',?_⟩
    rw[←hu,he]
    rw[mul_assoc,mul_assoc,mul_left_comm (normalize p),mul_left_comm (normalize p)]
  · have h:Simple p:=by
     rcases show p.natDegree=0∨p.natDegree=1 by omega with h|h
     · exact .scalar hi.ne_zero h
     · exact .one hi h
    exact⟨p*R,L,.mul h hr,hl,(mul_assoc ..).symm⟩
end Aster71.Contact.Rack19
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Contact.Rack19
open Aster71.Disc18 Hexa18 Scalar7109.Discs Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}{U V:Finset (Biv k)}
 {L:List (Finset (Biv k))}
abbrev Row:=ℕ×ℕ
abbrev Rows:=List Row
def combine(layers:Bool)(d j:ℕ):List ℕ→Rows
 | []=>[(d,j)]
 | e :: l=>
  if d=e then combine layers e (j+1) l
  else if layers then (d,j) :: combine layers e 1 l
  else (d-e,j) :: combine layers e (j+1) l
def collect(layers:Bool):List ℕ→Rows
 | []=>[]
 | d :: l=>combine layers d 1 l
inductive Safe:List ℕ→ Prop where
| nil:Safe []
| one {d:ℕ}:2≤d→ Safe [d]
| cons {d e:ℕ} {l:List ℕ}:(d=e∨e+2≤d)→ Safe (e::l)→ Safe (d::e::l)
inductive Covers:Rows→Biv k→ Prop where
| nil:Covers [] 1
| step {R F:Biv k} {l:Rows} {j:ℕ}:
  Pure19 R→ Covers l F→ Covers ((R.natDegree,j)::l) (R^j*F)
theorem Covers.single(hp:Pure19 P)(j:ℕ):Covers [(P.natDegree,j)] (P^j):=by
 simpa only[mul_one] using Covers.step (j:=j) hp Covers.nil
theorem Chain.again(h:Chain (U :: L))(j:ℕ)(layers:Bool):
  Safe ((joint U).natDegree :: L.map (fun V=>(joint V).natDegree)) ∧
  Covers (combine layers (joint U).natDegree j (L.map (fun V=>(joint V).natDegree)))
    ((joint U)^j*(L.map joint).prod):=by
 induction L generalizing U j with
 | nil=>
  simp only[List.map_nil,List.prod_nil,mul_one,combine]
  exact⟨.one h.here.two,Covers.single h.here j⟩
 | cons V L ih=>
  simp only[List.map_cons,List.prod_cons,combine]
  by_cases he:U=V
  · subst U
    obtain⟨hs,hp⟩:=ih h.tail (j+1)
    refine⟨.cons (Or.inl rfl) hs,?_⟩
    rw[if_pos rfl,←mul_assoc,←pow_succ]
    exact hp
  obtain⟨F,hF,hp⟩:=h.step he
  have hd:(joint U).natDegree=F.natDegree+(joint V).natDegree:=by
   rw[hp,natDegree_mul hF.ne_zero h.tail.here.ne_zero]
  have hf:=hF.two
  refine⟨.cons (Or.inr (by omega)) (ih h.tail 1).1,?_⟩
  rw[if_neg (by omega:(joint U).natDegree≠(joint V).natDegree)]
  split
  · have ht:=(ih h.tail 1).2
    rw[pow_one] at ht
    exact .step h.here ht
  · have hr:=(ih h.tail (j+1)).2
    rw[show(joint U).natDegree-(joint V).natDegree=F.natDegree by omega]
    rw[hp,mul_pow,mul_assoc,←mul_assoc ((joint V)^j),←pow_succ]
    exact .step hF hr
theorem Chain.forms(h:Chain L):
  Safe (L.map (fun V=>(joint V).natDegree)) ∧
  ∀layers,Covers (collect layers (L.map (fun V=>(joint V).natDegree))) (L.map joint).prod:=by
 cases L with
 | nil=>exact⟨.nil,fun _=> .nil⟩
 | cons U L=>
  refine⟨(h.again 1 true).1,fun layers=> ?_⟩
  simpa only[List.map_cons,List.prod_cons,collect,pow_one] using (h.again 1 layers).2
end Aster71.Contact.Rack19
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Rack19
open Aster71.Disc18 Hexa18 Triad18 Scalar7109.Discs Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}{ι:Type} [Fintype ι]
 {pin msg:ι→k}{t a d j m:ℕ}
def clip(t a x y:ℕ):ℕ:=(178286-a)*x+a*min y (x+t)
theorem clip_mono{x y u v:ℕ}(hx:x≤u)(hy:y≤v):
  clip t a x y≤clip t a u v:=
 Nat.add_le_add (Nat.mul_le_mul_left _ hx)
  (Nat.mul_le_mul_left _ (min_le_min hy (Nat.add_le_add_right hx _)))
theorem clip_add{x y u v:ℕ}(hx:x≤y)(hy:u≤v):
  clip t a (x+u) (y+v)≤clip t a x y+clip t a u v:=by
 have hl:min (y+v) (x+u+t)≤ min y (x+t)+min v (u+t):=by omega
 have hh:=Nat.mul_le_mul_left a hl
 rw[mul_add] at hh
 unfold clip
 rw[mul_add]
 omega
def bill(pin msg:ι→k)(t a:ℕ)(P:Biv k):=
 ∑i,clip t a (level (pin i) (msg i) 1 P) (level (pin i) (msg i) 2 P)
theorem bill_mul(hp:P≠0)(hq:Q≠0):
  bill pin msg t a (P*Q)≤bill pin msg t a P+bill pin msg t a Q:=by
 unfold bill
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro i _
 exact(clip_mono (level_mul hp hq _ _ 1) (level_mul hp hq _ _ 2)).trans
  (clip_add (level_shape hp _ _).1 (level_shape hq _ _).1)
theorem level_power(hp:P≠0)(hj:0<j)(α β:k)(v:ℕ):
  level α β v (P^j)≤j*level α β v P:=by
 induction j with
 | zero=>omega
 | succ j ih=>
  by_cases he:j=0
  · subst j
    simp
  rw[pow_succ,Nat.succ_mul]
  exact(level_mul (pow_ne_zero _ hp) hp _ _ _).trans (Nat.add_le_add_right (ih (by omega)) _)
theorem height_power(hp:P≠0)(j D:ℕ):j*height D P≤height D (P^j):=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[pow_succ,Nat.succ_mul]
  exact(Nat.add_le_add_right ih _).trans (height_mul (pow_ne_zero _ hp) hp _)
theorem clip_order{x y n:ℕ}(ha:a≤178286)(hx:n≤t+x)(hy:n≤y):
  178286*n≤clip t a x y+(178286-a)*t:=by
 have h:=Nat.add_le_add (Nat.mul_le_mul_left (178286-a) hx)
  (Nat.mul_le_mul_left a (le_min hy (by omega:n≤x+t)))
 rw[←add_mul,Nat.sub_add_cancel ha,mul_add] at h
 unfold clip
 omega
theorem bill_order(hc:Fintype.card ι=262144)(ha:a≤178286)
  {μ:ι→ℕ}(h:∀i,μ i≤t+level (pin i) (msg i) 1 P∧μ i≤level (pin i) (msg i) 2 P):
  178286*(∑i,μ i)≤bill pin msg t a P+(178286-a)*t*262144:=by
 have hd:=sum_le_sum (s:=univ) (fun i _=>clip_order ha (h i).1 (h i).2)
 rw[←mul_sum,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,mul_comm 262144] at hd
 exact hd
theorem bill_constant(hi:Function.Injective pin)(hp:P≠0)
  (hd:P.natDegree=0)(ha:a≤83858):
  bill pin msg t a P≤262144*height 132178 P:=by
 refine le_trans ?_ (dues_scalar (a:=178286-a) (b:=a) hi hp hd (by omega) 132178 msg)
 apply sum_le_sum
 intro i _
 exact Nat.add_le_add_left (Nat.mul_le_mul_left a (min_le_left ..)) _
theorem Simple.bill_bound(hi:Function.Injective pin)(ha:a≤83858)
  (hl:∀V:Biv k,Irreducible V→V.natDegree=1 →
   178286*(∑i,level (pin i) (msg i) 2 V)≤262144*(height 132178 V+m))
  (hp:Simple P):
  bill pin msg t a P≤262144*(height 132178 P+m*P.natDegree):=by
 induction hp with
 | scalar hn hd=>
  rw[hd,mul_zero,add_zero]
  exact bill_constant hi hn hd ha
 | @one V hv hd=>
  rw[hd,mul_one]
  refine le_trans ?_ (hl V hv hd)
  rw[mul_sum]
  apply sum_le_sum
  intro i _
  have hy:=(level_shape hv.ne_zero (pin i) (msg i)).1
  have hh:=clip_mono (t:=t) (a:=a) hy (le_refl (level (pin i) (msg i) 2 V))
  refine hh.trans ?_
  unfold clip
  rw[min_eq_left (by omega),←add_mul,Nat.sub_add_cancel (by omega)]
 | @mul P Q hp hq ih ij=>
  refine(bill_mul hp.ne_zero hq.ne_zero).trans ((Nat.add_le_add ih ij).trans ?_)
  rw[←mul_add,natDegree_mul hp.ne_zero hq.ne_zero,mul_add m]
  exact Nat.mul_le_mul_left _ (by have:=height_mul hp.ne_zero hq.ne_zero 132178;omega)
end Aster71.Contact.Rack19
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 950000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Rack19
open Aster71.Disc18 Hexa18 Triad18 Scalar7109.Discs Finset Polynomial
open scoped Classical
structure Tag where
 u:ℕ
 v:ℕ
 w:ℕ
 z:ℕ
 cost:ℕ
deriving Inhabited
def Approved(t a d j:ℕ)(p:Tag):Prop:=
 0<p.z∧p.u*(2*d-2)+p.v*d≤p.z*(262144*j) ∧
 p.u*(132178*d*(d-1))+p.v*(d*132178)+262144*p.w≤p.z*p.cost ∧
 ∀x∈range (d+1), ∀y∈Icc x (min (2*x) d),
  p.z*clip t a (j*x) (j*y) ≤
   p.u*(x*(x-1)+(y-x)^2)+p.v*(if y=d then x else 0)+p.w
instance (t a d j:ℕ) (p:Tag):Decidable (Approved t a d j p):=by
 unfold Approved
 infer_instance
variable{k:Type} [Field k]{P Q:Biv k}{ι:Type} [Fintype ι]
 {pin msg:ι→k}{t a d j m:ℕ}{p:Tag}
theorem Approved.at_point(h:Approved t a P.natDegree j p)(hp:Pure19 P)(hj:0<j)
  (α β:k):
  p.z*clip t a (level α β 1 (P^j)) (level α β 2 (P^j)) ≤
   p.u*Hexa18.load α β P+p.v*Hexa18.centerLoad α β P+p.w:=by
 have hs:=level_shape hp.ne_zero α β
 have ht:=shape hp.ne_zero α β
 have he:=hp.cap α β
 have hy:level α β 1 P*(level α β 1 P-1) +
   (level α β 2 P-level α β 1 P)^2≤Hexa18.load α β P:=by
  unfold Hexa18.load Hexa18.density Triad18.density
  omega
 have hv:(if level α β 2 P=P.natDegree then level α β 1 P else 0) ≤
   Hexa18.centerLoad α β P:=by
  unfold Hexa18.centerLoad
  split<;>split<;>omega
 have hz:=h.2.2.2 (level α β 1 P) (mem_range.mpr (by omega)) (level α β 2 P)
  (mem_Icc.mpr (by omega))
 exact(Nat.mul_le_mul_left _ (clip_mono (level_power hp.ne_zero hj α β 1)
  (level_power hp.ne_zero hj α β 2))).trans (hz.trans
   (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left p.u hy)
    (Nat.mul_le_mul_left p.v hv)) _))
variable(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][CharP E 2130706433]
include E in
theorem Approved.bound(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:Pure19 P)(hd:P.natDegree<2130706433)(hj:0<j)
  (h:Approved t a P.natDegree j p)(msg:ι→k):
  bill pin msg t a (P^j)+262144*(132178*(P.natDegree*j)) ≤
   262144*height 132178 (P^j)+p.cost:=by
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (height_floor hp.ne_zero 132178)
 have budget:=sum_le_sum (s:=univ) (fun i _=>h.at_point hp hj (pin i) (msg i))
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,card_univ,hc,
  smul_eq_mul] at budget
 have hl:bill pin msg t a (P^j)≤262144*j*e+p.cost:=by
  apply le_of_mul_le_mul_left _ h.1
  have hv:=Nat.mul_le_mul_left p.u (hp.six_bound E hi hd he msg)
  rw[mul_add,←mul_assoc p.u (2*P.natDegree-2)] at hv
  have hh:=Nat.mul_le_mul_left p.v (hp.center_bound E hi hd he msg)
  rw[mul_add,mul_add,←mul_assoc p.v P.natDegree e] at hh
  have hw:=Nat.mul_le_mul_right e h.2.1
  rw[add_mul] at hw
  rw[mul_add,←mul_assoc p.z (262144*j)]
  have hc':=h.2.2.1
  unfold bill
  omega
 have hh:=height_power hp.ne_zero j 132178
 rw[he,mul_add,mul_left_comm j,mul_comm j P.natDegree] at hh
 rw[mul_assoc 262144 j] at hl
 omega
end Aster71.Contact.Rack19
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Rack19
open Aster71.Disc18 Hexa18 Scalar7109.Discs Finset Polynomial
structure Ledger where
 a:ℕ
 data:List (List Tag)
def Ledger.atPair(s:Ledger)(d j:ℕ):=((s.data[d-2]?).getD [])[j-1]?.getD default
def Ledger.check(s:Ledger)(t:ℕ):Prop:=
 s.a≤83858∧ ∀d∈Icc 2 22, ∀j∈Icc 1 (22/d),Approved t s.a d j (s.atPair d j)
instance (s:Ledger) (t:ℕ):Decidable (s.check t):=by
 unfold Ledger.check
 infer_instance
def within(r:Row):=2≤r.1∧r.1≤22∧1≤r.2∧r.2≤22/r.1
instance (r:Row):Decidable (within r):=by unfold within;infer_instance
def amount(s:Ledger)(A:Rows):ℕ:=(A.map fun p=>(s.atPair p.1 p.2).cost).sum
variable{k:Type} [Field k]{P Q:Biv k}{ι:Type} [Fintype ι]
 {pin msg:ι→k}{t a d j m:ℕ}{s:Ledger}{A:Rows}
 {L:List (Finset (Biv k))}
theorem Chain.degree(h:Chain L):
  (L.map joint).prod≠0 ∧
   (L.map joint).prod.natDegree=(L.map (fun U=>(joint U).natDegree)).sum:=by
 induction L with
 | nil=>simp
 | cons U L ih=>
  obtain⟨hn,he⟩:=ih h.tail
  rw[List.map_cons,List.prod_cons,natDegree_mul h.here.ne_zero hn,he]
  exact⟨mul_ne_zero h.here.ne_zero hn,by simp⟩
theorem Covers.nz(h:Covers A P):P≠0:=by
 induction h with
 | nil=>exact one_ne_zero
 | step hp _ ih=>exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) ih
variable(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][CharP E 2130706433]
include E in
theorem Covers.bound(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hv:Covers A P)(hs:s.check t)(hr:∀p∈A,within p)(msg:ι→k):
  bill pin msg t s.a P+262144*(132178*P.natDegree)≤262144*height 132178 P+amount s A:=by
 induction hv with
 | nil=>
  simp only[amount,List.map_nil,List.sum_nil,natDegree_one,mul_zero,add_zero]
  exact bill_constant hi one_ne_zero natDegree_one hs.1
 | @step R F l j hp hF ih=>
  obtain⟨hd,hd',hj,hj'⟩:=hr _ (List.mem_cons_self ..)
  change 1≤j at hj
  have ht:=hs.2 R.natDegree (mem_Icc.mpr ⟨hd,hd'⟩) j (mem_Icc.mpr ⟨hj,hj'⟩)
  have ha:=ht.bound E hi hc hp (hd'.trans_lt (by decide)) hj msg
  have hb:=ih (fun p h=>hr p (List.mem_cons_of_mem _ h))
  have hx:=bill_mul (pin:=pin) (msg:=msg) (a:=s.a) (t:=t)
   (pow_ne_zero j hp.ne_zero) hF.nz
  have hy:=height_mul (pow_ne_zero j hp.ne_zero) hF.nz 132178
  rw[natDegree_mul (pow_ne_zero j hp.ne_zero) hF.nz,natDegree_pow,mul_comm j R.natDegree]
  change _≤_+((s.atPair R.natDegree j).cost+amount s l)
  omega
end Aster71.Contact.Rack19
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 950000
set_option maxRecDepth 9500
namespace Aster71.Contact.Rack19
def fits(d:ℕ)(l:List ℕ):Bool:=
 decide (2≤d) && match l with
  | []=>true
  | e :: _=>decide (d=e∨e+2≤d)
theorem Safe.two{l:List ℕ}(h:Safe l):∀d∈l,2≤d:=by
 induction h with
 | nil=>simp
 | one hd=>simpa
 | @cons d e l he hs ih=>
  have ht:=ih e (List.mem_cons_self ..)
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · omega
  · exact ih a ha
theorem Safe.fits_head{l:List ℕ}{d:ℕ}(h:Safe (d :: l)):fits d l=true:=by
 cases h with
 | one hd=>simp[fits,hd]
 | @cons d e l he hs=>
  have ht:2≤e:=hs.two _ (List.mem_cons_self ..)
  have hd:2≤d:=by omega
  simp[fits,hd,he]
theorem Safe.drop{A L:List ℕ}(h:Safe (A++L)):Safe L:=by
 induction A with
 | nil=>exact h
 | cons a A ih=>
  apply ih
  rw[List.cons_append] at h
  generalize A++L=G at h ⊢
  cases h with
  | one=>exact .nil
  | cons _ ht=>exact ht
theorem Safe.size{l:List ℕ}(h:Safe l):2*l.length≤l.sum:=by
 induction h with
 | nil=>simp
 | one hd=>simpa
 | @cons d e l _ hs ih=>
  have h:=(Safe.fits_head (d:=d) (l:=e::l) (Safe.cons (by assumption) hs))
  simp only[fits,Bool.and_eq_true,decide_eq_true_eq] at h
  rw[List.length_cons,List.sum_cons]
  omega
def traverse(f:List ℕ→Bool):ℕ→ℕ→ List ℕ→Bool
 | 0,_,l=>f l
 | r+1,b,l=>f l && Tests.check (fun d=>
   if fits d l then traverse f r (b-d) (d::l) else true) (b+1)
theorem traverse_ok{f:List ℕ→Bool}{r b:ℕ}{l:List ℕ}
  (ht:traverse f r b l=true)(A:List ℕ)(hl:A.length≤r)
  (hb:A.sum≤b)(hs:Safe (A++l)):f (A++l)=true:=by
 induction A using List.reverseRecOn generalizing r b l with
 | nil=>
  cases r with
  | zero=>exact ht
  | succ r=>rw[traverse,Bool.and_eq_true] at ht;exact ht.1
 | append_singleton A d ih=>
  simp only[List.length_append,List.length_cons,List.length_nil,List.sum_append,
   List.sum_cons,List.sum_nil,add_zero] at hl hb
  simp only[List.append_assoc,List.singleton_append] at hs ⊢
  cases r with
  | zero=>omega
  | succ r=>
   rw[traverse,Bool.and_eq_true] at ht
   have hh:fits d l=true:=Safe.fits_head (Safe.drop hs)
   have hu:=Tests.checked ht.2 (i:=d) (by omega)
   simp only[hh,if_true] at hu
   exact ih hu (by omega) (by omega) hs
def ready(t d g:ℕ)(s:Ledger)(A:Rows):Prop:=
 (∀p∈A,within p) ∧
  262144*g+(178286-s.a)*t*262144+amount s A≤262144*(132178*(d+t)+56108)
instance (t d g:ℕ) (s:Ledger) (A:Rows):Decidable (ready t d g s A):=by
 unfold ready
 infer_instance
def select(t:ℕ)(g:ℕ→ℕ)(M:List Ledger)(l:List ℕ):Bool:=
 let d:=l.sum
 M.any fun s=>[true,false].any fun layer=>decide (ready t d (g d) s (collect layer l))
theorem selected{t:ℕ}{g:ℕ→ℕ}{M:List Ledger}{l:List ℕ}
  (h:traverse (select t g M) 11 22 []=true)
  (hs:Safe l)(hd:l.sum≤22):
  ∃s∈M, ∃layer:Bool,ready t l.sum (g l.sum) s (collect layer l):=by
 have hh:=hs.size
 have hz:=traverse_ok h l (by omega) hd (by simpa)
 rw[List.append_nil] at hz
 simp only[select,List.any_eq_true,decide_eq_true_eq] at hz
 obtain⟨s,hmem,layer,_,hp⟩:=hz
 exact⟨s,hmem,layer,hp⟩
end Aster71.Contact.Rack19
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 32000000
set_option maxRecDepth 60000
namespace Aster71.Contact.Rack19
def neo1:Ledger:=⟨83858,[
 [⟨89143,0,178286,1,70302092092⟩,⟨178286,0,356572,1,140604184184⟩,⟨267429,0,534858,1,210906276276⟩,⟨356572,0,713144,1,281208368368⟩,⟨445715,0,891430,1,351510460460⟩,⟨534858,0,1069716,1,421812552552⟩,⟨624001,0,1248002,1,492114644644⟩,⟨713144,0,1426288,1,562416736736⟩,⟨802287,0,1604574,1,632718828828⟩,⟨891430,0,1782860,1,703020920920⟩,⟨980573,0,1961146,1,773323013012⟩],
 [⟨4199919,6285840,62914566,200,111580233148⟩,⟨8399839,12571680,125829126,200,223160462397⟩,⟨12599759,18857520,188743686,200,334740691646⟩,⟨26862639,11726080,231532326,200,433242494301⟩,⟨41125520,4594639,274320963,200,531744295007⟩,⟨267429,0,1604574,1,632718828828⟩,⟨624001,0,3744006,2,738171966966⟩],
 [⟨6295200,3492133,69200401,200,149859229449⟩,⟨6295200,3492133,69200401,100,299718458897⟩,⟨94428,52382,1038006,1,449577687056⟩,⟨15281657,3291914,122253259,100,580272190695⟩,⟨41798057,2838914,284069659,200,711327637628⟩],
 [⟨2971433,0,41071571,100,186218273298⟩,⟨11885733,0,164286271,200,372436542773⟩,⟨17828599,0,246429413,200,558654816070⟩,⟨11885733,0,155900471,100,722890213994⟩],
 [⟨1239609,118518,23735184,50,224630001196⟩,⟨89143,0,2029149,2,442705769538⟩,⟨267429,0,6087447,4,664058654307⟩],
 [⟨2184533,0,53485808,100,261483661731⟩,⟨178286,0,6008874,5,512988143199⟩,⟨267429,0,9013311,5,769482214798⟩],
 [⟨3565719,0,126251954,200,297447650822⟩,⟨178286,0,6008874,5,578971506541⟩],
 [⟨16384,0,682314,1,334788034560⟩,⟨2971433,0,138600381,100,646118393942⟩],
 [⟨2912711,0,151366939,200,371648015838⟩,⟨5590533,0,292351082,200,715715872093⟩],
 [⟨1273471,0,85010585,100,408007482765⟩,⟨1018777,0,63039380,40,783449623110⟩],
 [⟨89143,0,7628601,8,444389264559⟩],
 [⟨2184533,0,194282427,200,479872680960⟩],
 [⟨396191,0,42154451,40,514536599765⟩],
 [⟨1782859,0,230383779,200,549406100558⟩],
 [⟨1620781,0,249671079,200,584326785889⟩],
 [⟨1620781,0,249671079,200,618603840452⟩],
 [⟨371429,0,67178815,50,652670288843⟩],
 [⟨137143,0,28757247,20,686903603342⟩],
 [⟨1273471,0,306282651,200,721268011011⟩],
 [⟨1273471,0,306282651,200,754932980979⟩],
 [⟨1188573,0,324875323,200,788728979969⟩]]⟩
theorem nhT0:neo1.check 3:=by decide+kernel
def nen9:Ledger:=⟨53486,[
 [⟨89143,0,178286,1,70302092092⟩,⟨178286,0,356572,1,140604184184⟩,⟨267429,0,534858,1,210906276276⟩,⟨356572,0,713144,1,281208368368⟩,⟨445715,0,891430,1,351510460460⟩,⟨534858,0,1069716,1,421812552552⟩,⟨624001,0,1248002,1,492114644644⟩,⟨713144,0,1426288,1,562416736736⟩,⟨802287,0,1604574,1,632718828828⟩,⟨891430,0,1782860,1,703020920920⟩,⟨980573,0,1961146,1,773323013012⟩],
 [⟨7844559,1426320,55625286,200,106843440326⟩,⟨15689119,2852640,111250566,200,213686876752⟩,⟨23533679,4278960,166875846,200,320530313179⟩,⟨178286,0,1069716,1,421812552552⟩,⟨445715,0,2674290,2,527265690690⟩,⟨267429,0,1604574,1,632718828828⟩,⟨624001,0,3744006,2,738171966966⟩],
 [⟨8178399,839600,57901207,200,142972068397⟩,⟨16356799,1679200,115802407,200,285944135549⟩,⟨24535199,2518800,173703607,200,428916202701⟩,⟨160458,0,1176684,1,562968860784⟩,⟨160458,0,1711542,1,703178676336⟩],
 [⟨2971433,0,38034371,100,178256435730⟩,⟨11885733,0,152137471,200,356512867637⟩,⟨89143,0,1141031,1,534769299544⟩,⟨11885733,0,146788871,100,699004701290⟩],
 [⟨4457149,0,95383071,200,213391054900⟩,⟨8914299,0,190766121,200,426782102101⟩,⟨13371449,0,286149171,200,640173149302⟩],
 [⟨3565733,0,114102808,200,248532238362⟩,⟨7131439,0,228206191,200,497064480938⟩,⟨10697159,0,342309271,200,745596714969⟩],
 [⟨3565719,0,114103154,200,281523975686⟩,⟨7131439,0,228206191,200,563047835028⟩],
 [⟨2971433,0,134308882,200,317434243402⟩,⟨2971433,0,132525981,100,630194718806⟩],
 [⟨2912711,0,137010094,200,352830211959⟩,⟨1018777,0,60311631,40,698243094111⟩],
 [⟨1273471,0,76917740,100,386792575168⟩,⟨1018777,0,60311631,40,765573047264⟩],
 [⟨1114287,0,86468788,100,421087919369⟩],
 [⟨2139439,0,179711841,200,456125583387⟩],
 [⟨396191,0,38509811,40,490651087061⟩],
 [⟨1782859,0,212160579,200,525520587854⟩],
 [⟨1620781,0,231447879,200,560441273185⟩],
 [⟨1620781,0,231447879,200,594718327748⟩],
 [⟨371429,0,62623015,50,628784776139⟩],
 [⟨137143,0,26934927,20,663018090638⟩],
 [⟨1273471,0,288059451,200,697382498307⟩],
 [⟨1273471,0,288059451,200,731047468275⟩],
 [⟨1188573,0,306652123,200,764843467265⟩]]⟩
theorem nhL6:nen9.check 3:=by decide+kernel
def credit3(d:ℕ):ℕ:=([169358,200000,165532,140247,126402,119881,105530,97122,83446,81845,68180,54336,40491,39070,36666,20929,28370,17204,15379,13479,15872,9754,12147][d]?).getD 0
def book3:=[neo1,nen9]
theorem book3_ok:∀s∈book3,s.check 3:=by
 simp[book3,nhT0,nhL6]
theorem scan3:traverse (select 3 credit3 book3) 11 22 []=true:=by decide+kernel
end Aster71.Contact.Rack19
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 32000000
set_option maxRecDepth 60000
namespace Aster71.Contact.Rack19
def neo0:Ledger:=⟨59429,[
 [⟨89143,0,178286,1,70302092092⟩,⟨178286,0,356572,1,140604184184⟩,⟨267429,0,534858,1,210906276276⟩,⟨356572,0,713144,1,281208368368⟩,⟨445715,0,891430,1,351510460460⟩,⟨534858,0,1069716,1,421812552552⟩,⟨624001,0,1248002,1,492114644644⟩,⟨713144,0,1426288,1,562416736736⟩,⟨802287,0,1604574,1,632718828828⟩,⟨891430,0,1782860,1,703020920920⟩,⟨980573,0,1961146,1,773323013012⟩],
 [⟨7131400,2377199,57051603,200,107770303902⟩,⟨14262800,4754399,114103203,200,215540605854⟩,⟨21394200,7131599,171154803,200,323310907806⟩,⟨28525600,9508799,228206403,200,431081209758⟩,⟨42788479,2377360,270995046,200,529583014363⟩,⟨267429,0,1604574,1,632718828828⟩,⟨624001,0,3744006,2,738171966966⟩],
 [⟨7838800,1348999,59938803,200,144296162049⟩,⟨15677600,2697999,119877603,200,288592322809⟩,⟨23516400,4046999,179816403,200,432888483569⟩,⟨31355200,5395999,239755203,200,577184644329⟩,⟨42589942,1651085,279318351,200,708240092506⟩],
 [⟨2971433,0,38628671,100,179814357522⟩,⟨11885733,0,154514671,200,359628711221⟩,⟨89143,0,1158860,1,539443064920⟩,⟨11885733,0,154514671,100,719257422442⟩],
 [⟨89143,0,1931433,4,214948968993⟩,⟨89143,0,1931433,2,429897937986⟩,⟨267429,0,5794299,4,644846906979⟩],
 [⟨3961933,0,106971208,200,250182181566⟩,⟨3961933,0,106971208,100,500364363131⟩,⟨10697159,0,345875071,200,750270480345⟩],
 [⟨3565719,0,116480354,200,284639819270⟩,⟨7131439,0,232960674,200,569279630986⟩],
 [⟨2971433,0,136686082,200,320550086986⟩,⟨2971433,0,136686082,100,641100173972⟩],
 [⟨2912711,0,139387294,200,355946055543⟩,⟨2912711,0,139387294,100,711892111086⟩],
 [⟨1273471,0,78106340,100,389908418752⟩,⟨1018777,0,62485060,40,779816831558⟩],
 [⟨89143,0,7042305,8,425177517231⟩],
 [⟨2184533,0,179625027,200,460660933632⟩],
 [⟨396191,0,39222971,40,495324852437⟩],
 [⟨1782859,0,215726379,200,530194353230⟩],
 [⟨1697971,0,225828054,200,565318639945⟩],
 [⟨1620781,0,235554012,200,600100318394⟩],
 [⟨371429,0,63885912,50,635405993562⟩],
 [⟨137143,0,27520086,20,670687886683⟩],
 [⟨137143,0,27520086,20,705129732846⟩],
 [⟨1273471,0,294596754,200,739616042063⟩],
 [⟨1188573,0,313783712,200,774190983599⟩]]⟩
theorem nhL7:neo0.check 4:=by decide+kernel
def neo2:Ledger:=⟨83858,[
 [⟨89143,0,178286,1,70302092092⟩,⟨178286,0,356572,1,140604184184⟩,⟨267429,0,534858,1,210906276276⟩,⟨356572,0,713144,1,281208368368⟩,⟨445715,0,891430,1,351510460460⟩,⟨534858,0,1069716,1,421812552552⟩,⟨624001,0,1248002,1,492114644644⟩,⟨713144,0,1426288,1,562416736736⟩,⟨802287,0,1604574,1,632718828828⟩,⟨891430,0,1782860,1,703020920920⟩,⟨980573,0,1961146,1,773323013012⟩],
 [⟨4199919,6285840,62914566,200,111580233148⟩,⟨8399839,12571680,125829126,200,223160462397⟩,⟨12599759,18857520,188743686,200,334740691646⟩,⟨16799679,25143360,251658246,200,446320920895⟩,⟨31062559,18011920,294446886,200,544822723550⟩,⟨45325439,10880480,337235526,200,643324526205⟩,⟨59588320,3749039,380024163,200,741826326911⟩],
 [⟨6295200,3492133,69200401,200,149859229449⟩,⟨6295200,3492133,69200401,100,299718458897⟩,⟨94428,52382,1038006,1,449577687056⟩,⟨25180800,13968533,276801601,200,599436916505⟩,⟨37006171,10026742,312820977,200,730011105282⟩],
 [⟨2971433,0,41071571,100,186218273298⟩,⟨11885733,0,164286271,200,372436542773⟩,⟨17828599,0,246429413,200,558654816070⟩,⟨11885733,0,164286271,100,744873085546⟩],
 [⟨1239609,118518,23735184,50,224630001196⟩,⟨9916872,948145,189881468,200,449260001114⟩,⟨267429,0,6087447,4,664058654307⟩],
 [⟨2184533,0,53485808,100,261483661731⟩,⟨8738133,0,213943208,200,522967319762⟩,⟨267429,0,9013311,5,769482214798⟩],
 [⟨3565719,0,126251954,200,297447650822⟩,⟨7131439,0,252503874,200,594895294090⟩],
 [⟨16384,0,682314,1,334788034560⟩,⟨2971433,0,146457682,100,666715837076⟩],
 [⟨2912711,0,151366939,200,371648015838⟩,⟨2912711,0,149158894,100,737507774190⟩],
 [⟨1273471,0,85010585,100,408007482765⟩,⟨1018777,0,66393700,40,805432494662⟩],
 [⟨2383127,0,180758856,200,444822241737⟩],
 [⟨2184533,0,195762296,200,481812374855⟩],
 [⟨396191,0,42735434,40,518344129954⟩],
 [⟨1872457,0,225177958,200,555017755524⟩],
 [⟨873813,0,119557362,100,590609702355⟩],
 [⟨1620781,0,255097212,200,625715981498⟩],
 [⟨371429,0,68771712,50,661021656666⟩],
 [⟨137143,0,29474406,20,696303549787⟩],
 [⟨137143,0,29474406,20,730745395950⟩],
 [⟨1273471,0,314139954,200,765231705167⟩],
 [⟨1188573,0,333326912,200,799806646703⟩]]⟩
theorem nhX1:neo2.check 4:=by decide+kernel
def credit4(d:ℕ):ℕ:=([207108,200000,203282,177997,164152,157631,143280,134872,121196,119595,105930,92086,78241,76639,62637,49130,35285,33683,29411,15066,9202,10989,5377][d]?).getD 0
def book4:=[neo0,neo2]
theorem book4_ok:∀s∈book4,s.check 4:=by
 simp[book4,nhL7,nhX1]
theorem scan4:traverse (select 4 credit4 book4) 11 22 []=true:=by decide+kernel
end Aster71.Contact.Rack19
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Rack19
open Aster71.Disc18 Hexa18 Scalar7109.Discs Finset Polynomial
open Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
def Margin(b t m δ γ:ℕ)(g:ℕ→ℕ):Prop:=
 ∀d∈range (b-t+1),m*(b-t-d)+δ+10000≤g d+γ
instance (b t m δ γ:ℕ) (g:ℕ→ℕ):Decidable (Margin b t m δ γ g):=by
 unfold Margin
 infer_instance
def PairRate(b m δ γ:ℕ):Prop:=Margin b 3 m δ γ credit3∧Margin b 4 m δ γ credit4
instance (b m δ γ:ℕ):Decidable (PairRate b m δ γ):=by
 unfold PairRate
 infer_instance
variable{k:Type} [Field k][CharP k 2130706433]
 {ρ:K →+* k}{fam:Family}{μ:I→ℕ}
 {P:Biv k}{b t m δ γ L:ℕ}{g:ℕ→ℕ}{sheets:List Ledger}
theorem reserve(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][CharP E 2130706433]
  (hcheck:∀s∈sheets,s.check t)
  (hscan:traverse (select t g sheets) 11 22 []=true)
  (hmar:Margin b t m δ γ g)
  (hb:b≤25)(ht:3≤t)(hp:P≠0)(hd:P.natDegree+t≤b)
  (hf:height 132178 P+132178*t≤L)
  (hl:Linear ρ fam m)
  (hlo:∀i,μ i≤t+Scalar7109.Discs.level (grid ρ i) (word ρ fam i) 1 P ∧
   μ i≤Scalar7109.Discs.level (grid ρ i) (word ρ fam i) 2 P):
  178286*(∑i,μ i)+262144*δ≤262144*(L+46108+γ):=by
 obtain⟨R,A,hr,hA,rfl⟩:=split_chain hp
 obtain⟨hz,hdeg⟩:=hA.degree
 rw[natDegree_mul hr.ne_zero hz] at hd
 obtain⟨hshape,hforms⟩:=hA.forms
 obtain⟨s,hs,layer,hcert⟩:=selected hscan hshape (by omega)
 have hok:=hcheck s hs
 have hbil:=bill_order IRSProfile.card_index (a:=s.a) (hok.1.trans (by decide)) hlo
 change 178286*(∑i,μ i)≤_ at hbil
 have htab:=(hforms layer).bound E (grid_inj ρ) IRSProfile.card_index hok hcert.1 (word ρ fam)
 have hrem:=hr.bill_bound (t:=t) (grid_inj ρ) hok.1 hl
 have hsplit:=bill_mul (pin:=grid ρ) (msg:=word ρ fam) (t:=t) (a:=s.a) hr.ne_zero hz
 have hspl:=height_mul hr.ne_zero hz 132178
 have hm:=hmar (A.map (fun U=>(joint U).natDegree)).sum (mem_range.mpr (by omega))
 have hw:=Nat.mul_le_mul_left m (show R.natDegree≤b-t-(A.map (fun U=>
  (joint U).natDegree)).sum by omega)
 have hc:=hcert.2
 omega
end Aster71.Contact.Rack19
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
namespace Aster71.Contact.Harvest.RackProbe
open CrossJet19.Corner Pack19
def checked(v:Tri)(n z w:ℕ)(f:ℕ→ℤ):Bool:=
 Pack19.sweep 9 fun x=>
  if 9≤wt x+z∧(wt x=9→n≤size x) then
   decide (fastMoment x (Pack19.read w f)%2130706433=if x=v then 1 else 0)
  else true
def recovers(v:Tri)(n z w:ℕ):Prop:=
 ∃f:Tri→ℤ,(∀y,w<wt y→f y=0) ∧
  ∀x,wt x≤9→9≤wt x+z→(wt x=9→n≤size x) →
   (moment x f:ZMod 2130706433)=if x=v then 1 else 0
theorem emit{v:Tri}{n z w:ℕ}(f:ℕ→ℤ)(h:checked v n z w f=true):
  recovers v n z w:=by
 refine⟨Pack19.read w f,fun y hy=>if_neg (not_le.mpr hy),?_⟩
 intro x hx hw hn
 have hh:=sweep_ok h hx
 simp only[if_pos (And.intro hw hn),decide_eq_true_eq,fastMoment_eq] at hh
 rw[←ZMod.intCast_mod]
 change ((_%(2130706433:ℤ):ℤ):ZMod 2130706433)=_
 rw[hh]
 split<;>simp
def b610:ℕ→ℤ
 | 0=> -204
 | 1=> -99
 | 2=> -36
 | 3=> -8
 | 5=> -1065353216
 | 32=> -36
 | 33=> -13
 | 34=>1065353214
 | 512=> -36
 | 513=> -13
 | 514=>1065353214
 | _=>0
def b611:ℕ→ℤ
 | 0=> -162
 | 1=>1065353191
 | 2=>6
 | 3=>6
 | 4=>2
 | 5=> -532676608
 | 32=> -36
 | 33=> -2
 | 34=>532676610
 | 35=> -1065353216
 | 64=> -5
 | 512=>1065353193
 | 513=> -1065353216
 | 514=> -532676607
 | 544=>1065353214
 | _=>0
theorem rise61(v:Tri)(hv:wt v=9)(hn:size v=6):
  recovers v 6 1 5:=by
 have he:v=(3,3,0)∨v=(4,1,1):=by
  rcases v with ⟨i,j,r⟩
  change i+2*j+3*r=9 at hv
  change i+j+r=6 at hn
  simp only[Prod.mk.injEq]
  omega
 rcases he with rfl|rfl
 · exact emit b610 Kq
 · exact emit b611 Kq
def b630:ℕ→ℤ
 | 0=>204
 | 1=>105
 | 2=>42
 | 3=>7
 | 4=> -8
 | 5=>1065353206
 | 6=> -7
 | 7=>1065353214
 | 32=>105
 | 33=>47
 | 34=> -1065353202
 | 36=>1065353213
 | 37=> -2
 | 64=>47
 | 65=> -1065353199
 | 66=>4
 | 96=>16
 | 97=>4
 | 512=>87
 | 513=>37
 | 514=> -1065353206
 | 516=>1065353215
 | 544=>35
 | 545=> -1065353205
 | 546=>2
 | 576=>8
 | 1024=>23
 | 1025=> -1065353211
 | _=>0
def b631:ℕ→ℤ
 | 0=>162
 | 1=> -1065353080
 | 2=>105
 | 3=> -1065353143
 | 4=>46
 | 5=>532676633
 | 6=> -1065353206
 | 7=>532676611
 | 32=> -1065353122
 | 33=>71
 | 34=> -532676561
 | 35=>27
 | 36=> -532676596
 | 37=> -1065353213
 | 64=> -1065353173
 | 65=>532676635
 | 66=>13
 | 67=>4
 | 96=>12
 | 97=>4
 | 512=>81
 | 513=> -1065353158
 | 514=> -532676572
 | 515=>18
 | 516=>532676614
 | 544=> -1065353183
 | 545=> -532676590
 | 546=> -1065353210
 | 576=>6
 | 1024=> -1065353193
 | 1025=>532676618
 | _=>0
theorem rise63(v:Tri)(hv:wt v=9)(hn:size v=6):
  recovers v 6 3 7:=by
 have he:v=(3,3,0)∨v=(4,1,1):=by
  rcases v with ⟨i,j,r⟩
  change i+2*j+3*r=9 at hv
  change i+j+r=6 at hn
  simp only[Prod.mk.injEq]
  omega
 rcases he with rfl|rfl
 · exact emit b630 Kq
 · exact emit b631 Kq
def b720:ℕ→ℤ
 | 0=>168
 | 1=>42
 | 3=> -7
 | 4=> -4
 | 5=> -1
 | 32=>42
 | 33=>5
 | 34=> -2
 | 35=> -1
 | 64=>6
 | 512=>42
 | 513=>5
 | 514=> -2
 | 515=> -1
 | 544=>6
 | 1024=>6
 | _=>0
def b721:ℕ→ℤ
 | 0=>1065353185
 | 1=> -532676624
 | 2=>532676603
 | 4=> -1065353215
 | 5=> -266338303
 | 6=> -799014912
 | 32=>1065353206
 | 33=> -4
 | 34=> -799014913
 | 35=> -799014912
 | 36=> -532676608
 | 64=>266338302
 | 65=>1065353216
 | 512=>532676599
 | 513=> -3
 | 514=>266338304
 | 515=> -799014912
 | 544=> -799014914
 | 545=>532676608
 | 1024=>266338303
 | _=>0
theorem rise72(v:Tri)(hv:wt v=9)(hn:size v=7):
  recovers v 7 2 6:=by
 have he:v=(5,2,0)∨v=(6,0,1):=by
  rcases v with ⟨i,j,r⟩
  change i+2*j+3*r=9 at hv
  change i+j+r=7 at hn
  simp only[Prod.mk.injEq]
  omega
 rcases he with rfl|rfl
 · exact emit b720 Kq
 · exact emit b721 Kq
def rise(n z:ℕ):ℕ:=
 if n=6∧z=1 then 4 else if n=6∧z=3 then 2 else if n=7∧z=2 then 3
 else raiseGain 9 n z
theorem restore[Fact (Nat.Prime 2130706433)]{n:ℕ}{v:Tri}(hv:wt v=9)(hn:size v=n)(hu:n≤9)(z:ℕ):
  recovers v n z (9-rise n z):=by
 unfold rise
 split
 next h=>obtain⟨rfl,rfl⟩:=h;exact rise61 v hv hn
 split
 next h=>obtain⟨rfl,rfl⟩:=h;exact rise63 v hv hn
 split
 next h=>obtain⟨rfl,rfl⟩:=h;exact rise72 v hv hn
 exact recover_raise (show(2:ZMod 2130706433)≠0 by decide) z hv hu
end Aster71.Contact.Harvest.RackProbe
end
section
/- The lifting argument specializes Harvest.lift_single from CrossJetToll19 to the three extra moment identities. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.RackProbe
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n:ℕ}
open CrossJet19.Corner
theorem extract_nine[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=9)(hH:Raw.index H=9)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (heq:size (pos ν)=n)(hn:n≤9)(hmin:∀x∈H.support,ord x=9→n≤size (pos x))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+rise n z≤ν.degree+z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=9:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+9)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 letI:Fact (Nat.Prime 2130706433):=CharP.char_is_prime_of_pos k 2130706433
 obtain⟨f,hf,hf'⟩:=restore h₀ heq hn z
 have hv:∀x,wt x≤9→9≤wt x+z→(wt x=9→n≤size x) →
   (moment x f:Polynomial k)=if x=pos ν then 1 else 0:=by
  intro x hx he hn
  have hq:=congrArg (ZMod.castHom (dvd_refl 2130706433) (Polynomial k)) (hf' x hx he hn)
  simpa only[map_intCast,apply_ite,map_one,map_zero] using hq
 have h₁:=jet_diff hν h₀ he' hg hG hv hmin β j
 have h₂:m+9<(size (pos ν)+j)+(9-rise n z)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+rise n z≤ν.degree+z+j
 have hx:rise n z≤9:=by
  unfold rise raiseGain
  split_ifs<;>first | omega | (unfold gain;omega)
 omega
def second(n:ℕ):=if n≤6 then 4 else 5
def third(n:ℕ):=if n=5 then 5 else if n≤7 then 6 else 7
theorem gain_bounds(hn:5≤n)(hu:n≤9)(z:ℕ):
  second n≤rise n z+z∧third n≤2*rise n z+z∧third n≤rise n z+2*z:=by
 by_cases hx:z≤9
 · interval_cases n<;>interval_cases z<;>decide
 unfold second third
 split_ifs<;>omega
open Scalar7109.Discs Disc18 Disc18.Triad18 Disc18.Hexa18
theorem up[CharP k 2130706433](hν:ν 0=0)(hw:ord ν=9)(hH:Raw.index H=9)
  (hf:fiber H ν≠0)(hn:5≤ν.degree)(hu:ν.degree≤9)
  (hmin:∀x∈H.support,ord x=9→ν.degree≤size (pos x))(hm:Precision α β H m):
  m+second ν.degree≤ν.degree+level α β 2 (fiber H ν) ∧
  2*m+third ν.degree≤2*ν.degree+mid α β (fiber H ν) ∧
  m+third ν.degree≤ν.degree+level α β 3 (fiber H ν):=by
 have hx:size (pos ν)=ν.degree:=by rw[pos_degree ν,hν,zero_add]
 have hslot:=fun j=>extract_nine (j:=j) hν hw hH (fiber_coeff H ν) hx hu hmin hm
 refine⟨?_,?_,?_⟩
 · obtain⟨j,hj,he⟩:=attained hf α β 2
   rw[he]
   have h₁:=hslot j hj
   have h₂:=gain_bounds hn hu
    (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) (fiber H ν)).coeff j))
   omega
 · obtain⟨j,hj,he⟩:=mid_attain hf α β
   rw[he]
   have h₁:=hslot j hj
   have h₂:=gain_bounds hn hu
    (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) (fiber H ν)).coeff j))
   omega
 · obtain⟨j,hj,he⟩:=attained hf α β 3
   rw[he]
   have h₁:=hslot j hj
   have h₂:=gain_bounds hn hu
    (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) (fiber H ν)).coeff j))
   omega
end Aster71.Contact.Harvest.RackProbe
end
end
end
section
set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 55000
namespace Aster71.Contact.Rack19
open Disc18
theorem payFive:Hexa18.Net 132178 18 3778769 462018 963002 964649 0 0 10485760 1443658467872:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨65525713,0,154206174,20,by decide+kernel⟩
 · exact⟨36637084,8632973,289136577,25,by decide+kernel⟩
 · exact⟨156418543,27516184,1200920742,100,by decide+kernel⟩
 · exact⟨106581328,18414007,1632329608,100,by decide+kernel⟩
 · exact⟨86814813,0,1991061214,100,by decide+kernel⟩
 · exact⟨74544971,0,2276329725,100,by decide+kernel⟩
 · exact⟨66147273,0,2537943445,100,by decide+kernel⟩
 · exact⟨27720074,3418729,1456346419,50,by decide+kernel⟩
 · exact⟨54995955,5864879,2981846907,100,by decide+kernel⟩
 · exact⟨48657293,0,3359098734,100,by decide+kernel⟩
 · exact⟨20993089,0,1907036508,50,by decide+kernel⟩
 · exact⟨18049239,2448340,2143859106,50,by decide+kernel⟩
 · exact⟨33874189,6259071,4557222001,100,by decide+kernel⟩
 · exact⟨32656513,0,4802811727,100,by decide+kernel⟩
 · exact⟨30107253,0,5168035062,100,by decide+kernel⟩
 · exact⟨27843759,0,5543398970,100,by decide+kernel⟩
 · exact⟨26552939,0,5815934697,100,by decide+kernel⟩
end Aster71.Contact.Rack19
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 55000
namespace Aster71.Contact.Rack19
open Disc18
theorem payBank:Hexa18.Net 132178 18 3026630 1381933 1157790 407297 0 0 10485760 1475115746532:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨303424327,0,819439346,100,by decide+kernel⟩
 · exact⟨5788954,3671451,61339736,5,by decide+kernel⟩
 · exact⟨139480587,51740549,1302548478,100,by decide+kernel⟩
 · exact⟨57397991,0,827956626,50,by decide+kernel⟩
 · exact⟨48002315,836043,959496090,50,by decide+kernel⟩
 · exact⟨868263,0,21002455,1,by decide+kernel⟩
 · exact⟨713144,0,24880430,1,by decide+kernel⟩
 · exact⟨14789876,0,729173578,25,by decide+kernel⟩
 · exact⟨13774852,0,781680946,25,by decide+kernel⟩
 · exact⟨12225002,0,869409118,25,by decide+kernel⟩
 · exact⟨10775661,0,970941048,25,by decide+kernel⟩
 · exact⟨19240509,0,2144204172,50,by decide+kernel⟩
 · exact⟨18205197,0,2268331330,50,by decide+kernel⟩
 · exact⟨33767569,0,4865166030,100,by decide+kernel⟩
 · exact⟨31132081,0,5236017688,100,by decide+kernel⟩
 · exact⟨292085,0,55602275,1,by decide+kernel⟩
 · exact⟨275856,0,58726040,1,by decide+kernel⟩
end Aster71.Contact.Rack19
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 55000
namespace Aster71.Contact.Rack19
open Disc18
theorem paySeven:Hexa18.Net 132178 16 2218913 2055680 0 207814 883011 0 10485760 1486613930828:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨73644314,0,209283372,25,by decide+kernel⟩
 · exact⟨25979039,21686236,313925058,25,by decide+kernel⟩
 · exact⟨132831137,60606483,1342445178,100,by decide+kernel⟩
 · exact⟨28444693,0,422025616,25,by decide+kernel⟩
 · exact⟨22694454,0,507357986,25,by decide+kernel⟩
 · exact⟨41670403,0,1102381122,50,by decide+kernel⟩
 · exact⟨35291129,0,1271902956,50,by decide+kernel⟩
 · exact⟨62930117,0,2819282988,100,by decide+kernel⟩
 · exact⟨57947959,0,3041319873,100,by decide+kernel⟩
 · exact⟨50938857,0,3412802281,100,by decide+kernel⟩
 · exact⟨46328731,0,3721680723,100,by decide+kernel⟩
 · exact⟨8485827,0,806975610,20,by decide+kernel⟩
 · exact⟨7728741,0,878624812,20,by decide+kernel⟩
 · exact⟨17484751,0,2401845972,50,by decide+kernel⟩
 · exact⟨6515969,0,1026199987,20,by decide+kernel⟩
end Aster71.Contact.Rack19
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 55000
namespace Aster71.Contact.Rack19
open Disc18
theorem payNine:Hexa18.Net 132178 14 1473370 885257 0 526874 1415313 0 10485760 1498726317544:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨2852576,0,8557728,1,by decide+kernel⟩
 · exact⟨142628799,0,1283659206,100,by decide+kernel⟩
 · exact⟨71258559,0,712278287,50,by decide+kernel⟩
 · exact⟨56939887,0,855093195,50,by decide+kernel⟩
 · exact⟨94248179,0,2004660315,100,by decide+kernel⟩
 · exact⟨85477461,0,2191857414,100,by decide+kernel⟩
 · exact⟨71314399,0,2560097036,100,by decide+kernel⟩
 · exact⟨29714333,0,1493991716,50,by decide+kernel⟩
 · exact⟨13323552,0,824677694,25,by decide+kernel⟩
 · exact⟨4746419,0,365634707,10,by decide+kernel⟩
 · exact⟨43310901,0,3977984211,100,by decide+kernel⟩
 · exact⟨9985141,0,1072672760,25,by decide+kernel⟩
 · exact⟨18542561,0,2300419446,50,by decide+kernel⟩
end Aster71.Contact.Rack19
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 45000000
set_option maxRecDepth 55000
namespace Aster71.Contact.Rack19
open Disc18
theorem payWhole:Hexa18.Net 132178 18 1784369 1361567 1992752 0 0 0 10485760 1540651745363:=by
 refine⟨by decide,by decide,?_⟩
 intro d hd hd'
 interval_cases d
 · exact⟨63249708,0,230072584,25,Triple.pitch Kq⟩
 · exact⟨99637600,3722757,574501636,50,Triple.pitch Kq⟩
 · exact⟨6633753,0,53895540,4,Triple.pitch Kq⟩
 · exact⟨57299141,0,891453576,50,Triple.pitch Kq⟩
 · exact⟨1048576,0,19401358,1,Triple.pitch Kq⟩
 · exact⟨42099407,0,1165444325,50,Triple.pitch Kq⟩
 · exact⟨16555717,0,707952304,25,Triple.pitch Kq⟩
 · exact⟨11776851,0,630337427,20,Triple.pitch Kq⟩
 · exact⟨13506211,0,856371920,25,Triple.pitch Kq⟩
 · exact⟨2383167,0,191061382,5,Triple.pitch Kq⟩
 · exact⟨41782511,0,4271628665,100,Triple.pitch Kq⟩
 · exact⟨19561671,0,2281442513,50,Triple.pitch Kq⟩
 · exact⟨9071763,0,1224495555,25,Triple.pitch Kq⟩
 · exact⟨8316082,0,1323363230,25,Triple.pitch Kq⟩
 · exact⟨31155187,0,5633222172,100,Triple.pitch Kq⟩
 · exact⟨14584733,0,2995290872,50,Triple.pitch Kq⟩
 · exact⟨13654237,0,3182681461,50,Triple.pitch Kq⟩
end Aster71.Contact.Rack19
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 380000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Rack19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open Harvest.RackProbe Harvest
open BoxOrder19 (norm)
open scoped Classical Pointwise
def Tail(b n m L S:ℕ):Prop:=
 ∀{d a r p o f g w c:ℕ},Hexa18.Net 132178 d a r p o f g w c →
  b≤d+n→w*132178≤c→norm a r p o f g*262144≤178286*w →
  norm a r p o f g*262144*(132178+m)≤178286*c →
  norm a r p o f g*S +
   (r*RackProbe.second n+p*RackProbe.third n+o*RackProbe.third n+f*chargeUp 9 n 3 1+g*chargeUp 9 n 1 3)*262144+
   w*(132178*b)≤w*L+norm a r p o f g*n*262144+c*(b-n)
def TailRate(b m δ γ:ℕ):Prop:=
 (m≤5500∧δ≤γ+1900+(23-b)*3800) ∨
 (m≤8500∧δ+3700≤γ+(23-b)*8500) ∨
 (m≤14750∧δ+64700≤γ+(23-b)*14750)
instance (b m δ γ:ℕ):Decidable (TailRate b m δ γ):=by
 unfold TailRate
 infer_instance
def NineRate(b m δ γ:ℕ):Prop:=PairRate b m δ γ∧TailRate b m δ γ
instance (b m δ γ:ℕ):Decidable (NineRate b m δ γ):=by
 unfold NineRate
 infer_instance
variable{k:Type} [Field k][CharP k 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{μ:I→ℕ}{ν:Shape}
 {b n m δ γ L S:ℕ}
theorem Tail.raise(h:Tail b n m L S){j:ℕ}(hm:m≤j):Tail b n j L S:=by
 intro d a r p o f g w c hnet hb hc hw hm'
 exact h hnet hb hc hw ((Nat.mul_le_mul_left _ (Nat.add_le_add_left hm _)).trans hm')
theorem full_tail(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
  (hν:ν 0=0)(hw:ord ν=9)(hH:Raw.index H=9)
  (hf:fiber H ν≠0)(hn:5≤ν.degree)(hu:ν.degree≤9)
  (hmin:∀x∈H.support,ord x=9→ν.degree≤size (pos x))
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))(hl:Linear ρ fam m):
  Tail H.totalDegree ν.degree m (altitude 132178 H) (∑i,μ i):=by
 have hx (i:I):=lift_local hν hw hH (fiber_coeff H ν) hf hu hmin (hm i)
 have hy (i:I):=up hν hw hH hf hn hu hmin (hm i)
 have he:(3*RackProbe.second ν.degree+2)/3=RackProbe.second ν.degree:=by omega
 have hr:LocalLaw (grid ρ) (word ρ fam) μ H ν (3*RackProbe.second ν.degree):=by
  intro i
  rw[he]
  exact⟨(hx i).1,(hy i).1⟩
 intro d a r p o f g w c hnet hd hc hw' hp
 have h:=Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index hnet hf hd
  (hl.line _ hw' hp) hc hr (fun i=>(hy i).2.1) (fun i=>(hy i).2.2)
  (fun i=>(hx i).2.2.2.2.1) (fun i=>(hx i).2.2.2.2.2)
 rw[he] at h
 exact h
end Aster71.Contact.Rack19
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
namespace Aster71.Contact.Rack19
variable{b L S m δ γ n:ℕ}
theorem pointFive5(hb:b≤23)(h:Tail b 5 5500 L S):
  7131440*S+3011071705088+10485760*(132178*b) ≤
   10485760*L+9347321036800+1443658467872*(b-5):=by
 exact h payFive (by omega) Dp Dp Dp
theorem pointFive6(hb:b≤23)(h:Tail b 6 5500 L S):
  7131440*S+3516393848832+10485760*(132178*b) ≤
   10485760*L+11216785244160+1443658467872*(b-6):=by
 exact h payFive (by omega) Dp Dp Dp
theorem pointBank5(hb:b≤23)(h:Tail b 5 8500 L S):
  7131440*S+3500452610048+10485760*(132178*b) ≤
   10485760*L+9347321036800+1475115746532*(b-5):=by
 exact h payBank (by omega) Dp Dp Dp
theorem pointBank6(hb:b≤23)(h:Tail b 6 8500 L S):
  7131440*S+3910730776576+10485760*(132178*b) ≤
   10485760*L+11216785244160+1475115746532*(b-6):=by
 exact h payBank (by omega) Dp Dp Dp
theorem pointSeven7(hb:b≤23)(h:Tail b 7 8500 L S):
  7131440*S+4641616297984+10485760*(132178*b) ≤
   10485760*L+13086249451520+1486613930828*(b-7):=by
 exact h paySeven (by omega) Dp Dp Dp
theorem pointSeven8(hb:b≤23)(h:Tail b 8 8500 L S):
  7131440*S+4927569526784+10485760*(132178*b) ≤
   10485760*L+14955713658880+1486613930828*(b-8):=by
 exact h paySeven (by omega) Dp Dp Dp
theorem pointNine9(hb:b≤23)(h:Tail b 9 8500 L S):
  7131440*S+5466284359680+10485760*(132178*b) ≤
   10485760*L+16825177866240+1498726317544*(b-9):=by
 exact h payNine (by omega) Dp Dp Dp
theorem pointWhole5(hb:b≤23)(h:Tail b 5 14750 L S):
  7131440*S+4039646380032+10485760*(132178*b) ≤
   10485760*L+9347321036800+1540651745363*(b-5):=by
 exact h payWhole (by omega) Dp Dp Dp
theorem pointWhole6(hb:b≤23)(h:Tail b 6 14750 L S):
  7131440*S+4562034360320+10485760*(132178*b) ≤
   10485760*L+11216785244160+1540651745363*(b-6):=by
 exact h payWhole (by omega) Dp Dp Dp
theorem pointWhole7(hb:b≤23)(h:Tail b 7 14750 L S):
  7131440*S+4918960979968+10485760*(132178*b) ≤
   10485760*L+13086249451520+1540651745363*(b-7):=by
 exact h payWhole (by omega) Dp Dp Dp
theorem pointWhole8(hb:b≤23)(h:Tail b 8 14750 L S):
  7131440*S+5441348960256+10485760*(132178*b) ≤
   10485760*L+14955713658880+1540651745363*(b-8):=by
 exact h payWhole (by omega) Dp Dp Dp
theorem pointWhole9(hb:b≤23)(h:Tail b 9 14750 L S):
  7131440*S+5441348960256+10485760*(132178*b) ≤
   10485760*L+16825177866240+1540651745363*(b-9):=by
 exact h payWhole (by omega) Dp Dp Dp
theorem tail_bound(hb:20≤b∧b≤23)(hn:5≤n)(ht:n≤9)
  (h:Tail b n m L S)(hp:TailRate b m δ γ):
  178286*S+262144*δ≤262144*(L+46108+γ):=by
 rcases hp with ⟨hm,hd⟩|⟨hm,hd⟩|⟨hm,hd⟩
 · interval_cases n
   · have:=pointFive5 hb.2 (h.raise (by omega))
     omega
   · have:=pointFive6 hb.2 (h.raise (by omega))
     omega
   · have:=pointSeven7 hb.2 (h.raise (by omega))
     omega
   · have:=pointSeven8 hb.2 (h.raise (by omega))
     omega
   · have:=pointNine9 hb.2 (h.raise (by omega))
     omega
 · interval_cases n
   · have:=pointBank5 hb.2 (h.raise (by omega))
     omega
   · have:=pointBank6 hb.2 (h.raise (by omega))
     omega
   · have:=pointSeven7 hb.2 (h.raise (by omega))
     omega
   · have:=pointSeven8 hb.2 (h.raise (by omega))
     omega
   · have:=pointNine9 hb.2 (h.raise (by omega))
     omega
 · interval_cases n
   · have:=pointWhole5 hb.2 (h.raise (by omega))
     omega
   · have:=pointWhole6 hb.2 (h.raise (by omega))
     omega
   · have:=pointWhole7 hb.2 (h.raise (by omega))
     omega
   · have:=pointWhole8 hb.2 (h.raise (by omega))
     omega
   · have:=pointWhole9 hb.2 (h.raise (by omega))
     omega
end Aster71.Contact.Rack19
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Rack19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open Harvest
variable{k:Type} [Field k][CharP k 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{μ:I→ℕ}
 {b m δ γ:ℕ}
theorem limitNine(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
  (hh:H≠0)(hb:H.totalDegree=b)(hb':20≤b∧b≤23)(hu:Raw.index H=9)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))(hl:Linear ρ fam m)
  (hprice:NineRate b m δ γ):
  178286*(∑i,μ i)+262144*δ≤262144*(altitude 132178 H+46108+γ):=by
 obtain⟨ν,hν,hw,hf,hn,hn',_,hmin⟩:=Broad19.Jet.exists_minimal hh hu
 by_cases htop:5≤ν.degree
 · have ht:Tail H.totalDegree ν.degree m (altitude 132178 H) (∑i,μ i):=full_tail E hν hw hu hf htop hn' hmin hm hl
   rw[hb] at ht
   exact tail_bound hb' htop hn' ht hprice.2
 have hs:ν.degree=3∨ν.degree=4:=by omega
 have he:chargeUp 9 ν.degree 1 1=ν.degree:=by
  rcases hs with h|h<;>rw[h]<;>decide
 have hlocal (i:I):
   μ i≤ν.degree+Scalar7109.Discs.level (grid ρ i) (word ρ fam i) 1 (fiber H ν) ∧
   μ i≤Scalar7109.Discs.level (grid ρ i) (word ρ fam i) 2 (fiber H ν):=by
  have hx:=lift_local hν hw hu (fiber_coeff H ν) hf hn' hmin (hm i)
  have hh':=hx.2.1
  rw[he] at hh'
  exact⟨hx.1,by omega⟩
 have hd:=fiber_degree hf
 rw[hb] at hd
 have hheight:=fiber_height hf 132178
 rcases hs with h|h
 · rw[h] at hd hheight hlocal
   exact reserve E book3_ok scan3 hprice.1.1 (by omega) (by decide) hf hd hheight hl hlocal
 · rw[h] at hd hheight hlocal
   exact reserve E book4_ok scan4 hprice.1.2 (by omega) (by decide) hf hd hheight hl hlocal
end Aster71.Contact.Rack19
end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Rack19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open Harvest
theorem tail_small{b n m L S δ γ:ℕ}(hb:b=18)(hn:5≤n)(ht:n≤9)
  (h:Tail b n m L S)(hp:TailRate b m δ γ):
  178286*S+262144*δ≤262144*(L+46108+γ):=by
 rcases hp with ⟨hm,hd⟩|⟨hm,hd⟩|⟨hm,hd⟩
 · interval_cases n
   · have:=pointFive5 (show b≤23 by omega) (h.raise (by omega))
     omega
   · have:=pointFive6 (show b≤23 by omega) (h.raise (by omega))
     omega
   · have:=pointSeven7 (show b≤23 by omega) (h.raise (by omega))
     omega
   · have:=pointSeven8 (show b≤23 by omega) (h.raise (by omega))
     omega
   · have:=pointNine9 (show b≤23 by omega) (h.raise (by omega))
     omega
 · interval_cases n
   · have:=pointBank5 (show b≤23 by omega) (h.raise (by omega))
     omega
   · have:=pointBank6 (show b≤23 by omega) (h.raise (by omega))
     omega
   · have:=pointSeven7 (show b≤23 by omega) (h.raise (by omega))
     omega
   · have:=pointSeven8 (show b≤23 by omega) (h.raise (by omega))
     omega
   · have:=pointNine9 (show b≤23 by omega) (h.raise (by omega))
     omega
 · interval_cases n
   · have:=pointWhole5 (show b≤23 by omega) (h.raise (by omega))
     omega
   · have:=pointWhole6 (show b≤23 by omega) (h.raise (by omega))
     omega
   · have:=pointWhole7 (show b≤23 by omega) (h.raise (by omega))
     omega
   · have:=pointWhole8 (show b≤23 by omega) (h.raise (by omega))
     omega
   · have:=pointWhole9 (show b≤23 by omega) (h.raise (by omega))
     omega
variable{k:Type} [Field k][CharP k 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{μ:I→ℕ}
 {m δ γ:ℕ}
theorem limitSmall(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
  (hh:H≠0)(hb:H.totalDegree=18)(hu:Raw.index H=9)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))(hl:Linear ρ fam m)
  (hprice:NineRate 18 m δ γ):
  178286*(∑i,μ i)+262144*δ≤262144*(altitude 132178 H+46108+γ):=by
 obtain⟨ν,hν,hw,hf,hn,hn',_,hmin⟩:=Broad19.Jet.exists_minimal hh hu
 by_cases htop:5≤ν.degree
 · have ht:Tail H.totalDegree ν.degree m (altitude 132178 H) (∑i,μ i):=full_tail E hν hw hu hf htop hn' hmin hm hl
   rw[hb] at ht
   exact tail_small rfl htop hn' ht hprice.2
 have hs:ν.degree=3∨ν.degree=4:=by omega
 have he:chargeUp 9 ν.degree 1 1=ν.degree:=by
  rcases hs with h|h<;>rw[h]<;>decide
 have hlocal (i:I):
   μ i≤ν.degree+Scalar7109.Discs.level (grid ρ i) (word ρ fam i) 1 (fiber H ν) ∧
   μ i≤Scalar7109.Discs.level (grid ρ i) (word ρ fam i) 2 (fiber H ν):=by
  have hx:=lift_local hν hw hu (fiber_coeff H ν) hf hn' hmin (hm i)
  have hh':=hx.2.1
  rw[he] at hh'
  exact⟨hx.1,by omega⟩
 have hd:=fiber_degree hf
 rw[hb] at hd
 have hheight:=fiber_height hf 132178
 rcases hs with h|h
 · rw[h] at hd hheight hlocal
   exact reserve E book3_ok scan3 hprice.1.1 (by omega) (by decide) hf hd hheight hl hlocal
 · rw[h] at hd hheight hlocal
   exact reserve E book4_ok scan4 hprice.1.2 (by omega) (by decide) hf hd hheight hl hlocal
end Aster71.Contact.Rack19
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace GablePass19
open SlideBounds19
variable{dep gc:ℕ}{cost:ℕ→ℕ}
open Scalar7109.Discs DiscMark18 BoxOrder19
open Rack19 (Linear)
variable{k₁:Type} [Field k₁][CharP k₁ 2130706433]
 {ρ:K →+* k₁}{fam:Family}{P H:Form k₁}{μ:I→ℕ}
 {δ ε α β B:ℕ}
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:Lane18}
theorem naB9(h:Rack19.NineRate 18 β δ ε):
  Limit 18 9 q β δ ε:=by
 intro k _ _ ρ fam H μ E _ _ _ _ _ hh hb hu hm hl _
 exact Rack19.limitSmall E hh hb hu hm hl h
end GablePass19
end Aster71.Contact
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 38000
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na2L(gg:ℕ):Band 3 18 9 82944000000000000 2375910 2424204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1538425,619933,3999999,1181542,3185,0,⟨110172311097833712799587,4663313950123447567612,0⟩⟩,⟨213718850282975361038955453,1052989220,(Aster71.Swell.mesh18 348712 3 1 269937681 71446234 [33073734,10338494,5044581,2758335,1650162])⟩⟩ Kq
theorem na2S(gg:ℕ):Band 3 18 9 82944000000000000 2424205 2478204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1577686,635513,3999999,1207985,3209,0,⟨120796812454916027263471,5153857481023962097785,0⟩⟩,⟨235110586359879561497479542,1078865249,(Aster71.Swell.mesh18 595793 5 1 274217395 73858247 [33752144,10438013,5072001,2765645,1656097])⟩⟩ Kq
theorem na20(gg:ℕ):Band 3 18 9 82944000000000000 2478205 2516204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1584929,641713,3999999,1211119,3195,0,⟨123923087129359666645244,5279818369897366898300,0⟩⟩,⟨242805760086951722059562600,1089123710,(Aster71.Swell.mesh18 120321 1 1 276202092 74410282 [34462561,10464477,5076077,2766428,1654054])⟩⟩ Kq
theorem na2M(gg:ℕ):Band 3 18 9 82944000000000000 2516205 2554204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1537763,626428,3999999,1176950,3183,0,⟨111365627119114534600398,4736617131583896882160,0⟩⟩,⟨219994704355858025083256620,1063696418,(Aster71.Swell.mesh18 469821 4 1 271487495 72431241 [33438409,10360081,5041885,2753200,1647742])⟩⟩ Kq
theorem na2N(gg:ℕ):Band 3 18 9 82944000000000000 2554205 2618204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1600035,656334,3999999,1224591,3231,0,⟨131778178212789900078408,5697257245430629993656,0⟩⟩,⟨261134958824142483133875151,1113309791,(Aster71.Swell.mesh18 615313 5 1 279233907 77334135 [34523420,10525664,5083895,2763805,1652271])⟩⟩ Kq
theorem na2O(gg:ℕ):Band 3 18 9 82944000000000000 2618205 2669204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1513983,627464,3999999,1160638,3125,0,⟨107799134453987475189622,4683621939811962939453,0⟩⟩,⟨232367886281457623544522868,1065292488,(Aster71.Swell.mesh18 188239 1 1 309042578 163809532 [26931054,8306127])⟩⟩ Kq
theorem na2P(gg:ℕ):Band 3 18 9 82944000000000000 2669205 2729204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1530643,640354,3999999,1174234,3144,0,⟨115018707404084095356576,4992590117204236795278,0⟩⟩,⟨248901966365429052140911963,1086631532,(Aster71.Swell.mesh18 192106 1 1 313281539 168028270 [27002598,8313144])⟩⟩ Kq
theorem na2Q(gg:ℕ):Band 3 18 9 82944000000000000 2729205 2794204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1609130,681086,3999999,1234006,3202,0,⟨142667567010278748723110,6347884398828744786220,0⟩⟩,⟨311889781437849277608398488,1154190775,(Aster71.Swell.mesh18 817303 4 1 327220176 181098078 [27412688,8366547])⟩⟩ Kq
theorem na2R(gg:ℕ):Band 3 18 9 82944000000000000 2794205 2863204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1569783,672775,3999999,1204850,3112,0,⟨131921444701507390706851,5963118950724379982486,0⟩⟩,⟨293967519509359858057871489,1140301691,(Aster71.Swell.mesh18 605497 3 1 324843142 177726506 [28103881,8324176])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 38000
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na24(gg:ℕ):Band 3 18 9 82944000000000000 2692205 2769204 gg 5500 14750:=by
 refine nab6 (δ:=0) (ε:=61892) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1517363,647677,3999999,1453276,18062,3,⟨213659518255187549689067,711003046587699,19029021618730957272831⟩⟩,⟨254453609953128262004554216,1098650963,(Aster71.Swell.mesh18 194303 1 1 313307231 172570254 [24968564,8285986])⟩⟩ Kq
theorem na25(gg:ℕ):Band 3 18 9 82944000000000000 2769205 2855204 gg 5500 14750:=by
 refine nab6 (δ:=0) (ε:=61892) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1540572,670687,3999841,1490043,18635,3,⟨240093935951956412142039,0,21508659236659945360232⟩⟩,⟨285362610046719531499819116,1136725643,(Aster71.Swell.mesh18 201206 1 1 320916020 180010413 [25205171,8288646])⟩⟩ Kq
theorem na26(gg:ℕ):Band 3 18 9 82944000000000000 2855205 2945204 gg 5500 14750:=by
 refine nab6 (δ:=0) (ε:=61892) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1515630,666732,3999999,1468908,18015,3,⟨232918755688176621016921,0,20470339496983818039409⟩⟩,⟨257084636486471027399861048,1130088665,(Aster71.Swell.mesh18 500049 4 1 269620180 89820189 [24501334,10446538,5015699,2720475,1622126])⟩⟩ Kq
theorem na27(gg:ℕ):Band 3 18 9 82944000000000000 2945205 3039204 gg 5500 14750:=by
 refine nab6 (δ:=0) (ε:=61892) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1512834,678643,3999999,1481526,18271,3,⟨244773290785687852134699,0,21615792237269325999138⟩⟩,⟨269763722130990169898840081,1149737250,(Aster71.Swell.mesh18 254491 2 1 272042908 92058768 [24748506,10472977,5010468,2713919,1614965])⟩⟩ Kq
theorem na28(gg:ℕ):Band 3 18 9 82944000000000000 3039205 3126204 gg 5500 14750:=by
 refine nab6 (δ:=0) (ε:=61892) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1524944,697846,3999999,1497565,18185,3,⟨266830607111890780049803,0,23221783766540687583458⟩⟩,⟨294248324444873729322830823,1181496140,(Aster71.Swell.mesh18 130846 1 1 276265725 95596649 [25162130,10532754,5015246,2708213,1611095])⟩⟩ Kq
theorem na29(gg:ℕ):Band 3 18 9 82944000000000000 3126205 3219204 gg 5500 14750:=by
 refine nab6 (δ:=0) (ε:=61892) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1521481,713074,3999999,1510703,18477,3,⟨282469614676681996492898,0,24737018283028929856635⟩⟩,⟨312067855602870012336371364,1206630928,(Aster71.Swell.mesh18 401104 3 1 279363911 98480172 [25460051,10560738,5008107,2699943,1602707])⟩⟩ Kq
theorem na3a(gg:ℕ):Band 3 18 9 82944000000000000 3219205 3319204 gg 5500 14750:=by
 refine nab6 (δ:=0) (ε:=61892) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1508122,725904,3999999,1503752,18133,3,⟨292701801663432482535286,0,25293696680155363844900⟩⟩,⟨325349806404019426267269463,1227769756,(Aster71.Swell.mesh18 136107 1 1 281781556 100971176 [25685098,10571033,4994336,2686681,1594983])⟩⟩ Kq
theorem na3b(gg:ℕ):Band 3 18 9 82944000000000000 3319205 3463323 gg 5500 14750:=by
 refine nab6 (δ:=0) (ε:=61892) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1480019,737956,3999999,1500868,18271,3,⟨299778897393207483550910,0,26093967328794041663810⟩⟩,⟨321509242296413557091411381,1247569222,(Aster71.Swell.mesh18 184489 2 1 260726640 52898350 [20643582,11007700,5983876,3471840,2149889,1412443,969866,695436,511714])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 38000
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na2T(gg:ℕ):Band 3 18 9 82944000000000000 2863205 2934204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1507537,655496,3999999,1159743,3077,0,⟨116161152132879397329139,5211256688797111370636,0⟩⟩,⟨298152066362975768524056624,1111508707,[(327748,427986506),(655496,759912116)]⟩⟩ Kq
theorem na2U(gg:ℕ):Band 3 18 9 82944000000000000 2934205 3004204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1699183,751208,3999999,1304668,3242,0,⟨190744005118230065245976,8931796243168762031023,0⟩⟩,⟨498230239591725052203158077,1270337862,[(375604,481158121),(751208,865755943)]⟩⟩ Kq
theorem na2V(gg:ℕ):Band 3 18 9 82944000000000000 3004205 3082204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1475033,662501,3999999,1136893,2991,0,⟨113049722925799334822389,5197370501815968113610,0⟩⟩,⟨300870293978938612322656476,1122923152,[(331250,431326393),(662500,767350034)]⟩⟩ Kq
theorem na2W(gg:ℕ):Band 3 18 9 82944000000000000 3082205 3178204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1541092,706699,3999999,1187521,3016,0,⟨138691946033672303186441,6609706718152656210651,0⟩⟩,⟨378875609984849234606279190,1196183621,[(353349,455662635),(706698,816103860)]⟩⟩ Kq
theorem na2X(gg:ℕ):Band 3 18 9 82944000000000000 3178205 3281204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1509903,711997,3999999,1164263,2905,0,⟨134403337483284779891918,6545045142106359065322,0⟩⟩,⟨379406983147531261678296292,1204803168,[(355998,458143682),(711996,821708958)]⟩⟩ Kq
theorem na2Y(gg:ℕ):Band 3 18 9 82944000000000000 3281205 3369204 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1634441,798540,3561147,1257197,2902,0,⟨192813499642670145157058,10026759566666371974024,0⟩⟩,⟨565345499982256024451540039,1345855076,[(399270,499126156),(798540,913615858)]⟩⟩ Kq
theorem na2Z(gg:ℕ):Band 3 18 9 82944000000000000 3369205 3463323 gg 0 5500:=by
 refine nab6 (δ:=10929) (ε:=0) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1677189,846333,3480204,1290393,2914,0,⟨226288079561682983852450,12066213050395552196354,0⟩⟩,⟨685011948010593686453308561,1424598310,[(423166,524004588),(846332,965618547)]⟩⟩ Kq
theorem na21(gg:ℕ):Band 3 18 9 82944000000000000 2375910 2524204 gg 5500 14750:=by
 refine nab6 (δ:=0) (ε:=61892) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1324435,545235,3999999,1251119,16013,3,⟨110715827922786042447789,0,10144568470619985731316⟩⟩,⟨136074344505509996264345495,928783089,[(163570,277748716),(327140,417977639),(490711,581640855),(654281,753424707)]⟩⟩ Kq
theorem na22(gg:ℕ):Band 3 18 9 82944000000000000 2524205 2614204 gg 5500 14750:=by
 refine nab6 (δ:=0) (ε:=61892) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1505552,627645,3999999,1428176,18022,3,⟨192387089878111823981254,0,17395890542099184372815⟩⟩,⟨230881089124525128517614288,1065550634,[(188293,306822821),(376586,472876603),(564880,663704538),(753173,862824618)]⟩⟩ Kq
theorem na23(gg:ℕ):Band 3 18 9 82944000000000000 2614205 2692204 gg 5500 14750:=by
 refine nab6 (δ:=0) (ε:=61892) ?_ (naB9 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨82708909547,88285,235,3974083,213200⟩) Kq) ⟨⟨1527458,645276,3999999,1460551,18481,3,⟨212361172135000308488661,0,19244406772722338754113⟩⟩,⟨253461896727678697006023196,1094736553,[(193582,312720541),(387165,484439451),(580748,681137517),(774331,886137233)]⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 38000
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem no4l:Low 3 18 9 82944000000000000 2375910 3463323:=by
 apply Band.all
 intro gc hg
 interval_cases gc
 · exact(Band.line (x:=5500) (Band.height (k:=2794204) (Band.height (k:=2554204) (Band.height (k:=2478204) (Band.height (k:=2424204) (na2L 0) (na2S 0)) (Band.height (k:=2516204) (na20 0) (na2M 0))) (Band.height (k:=2669204) (Band.height (k:=2618204) (na2N 0) (na2O 0)) (Band.height (k:=2729204) (na2P 0) (na2Q 0)))) (Band.height (k:=3082204) (Band.height (k:=2934204) (Band.height (k:=2863204) (na2R 0) (na2T 0)) (Band.height (k:=3004204) (na2U 0) (na2V 0))) (Band.height (k:=3281204) (Band.height (k:=3178204) (na2W 0) (na2X 0)) (Band.height (k:=3369204) (na2Y 0) (na2Z 0))))) (Band.height (k:=2855204) (Band.height (k:=2614204) (Band.height (k:=2524204) (na21 0) (na22 0)) (Band.height (k:=2692204) (na23 0) (Band.height (k:=2769204) (na24 0) (na25 0)))) (Band.height (k:=3126204) (Band.height (k:=2945204) (na26 0) (Band.height (k:=3039204) (na27 0) (na28 0))) (Band.height (k:=3219204) (na29 0) (Band.height (k:=3319204) (na3a 0) (na3b 0))))))
 · exact(Band.line (x:=5500) (Band.height (k:=2794204) (Band.height (k:=2554204) (Band.height (k:=2478204) (Band.height (k:=2424204) (na2L 1) (na2S 1)) (Band.height (k:=2516204) (na20 1) (na2M 1))) (Band.height (k:=2669204) (Band.height (k:=2618204) (na2N 1) (na2O 1)) (Band.height (k:=2729204) (na2P 1) (na2Q 1)))) (Band.height (k:=3082204) (Band.height (k:=2934204) (Band.height (k:=2863204) (na2R 1) (na2T 1)) (Band.height (k:=3004204) (na2U 1) (na2V 1))) (Band.height (k:=3281204) (Band.height (k:=3178204) (na2W 1) (na2X 1)) (Band.height (k:=3369204) (na2Y 1) (na2Z 1))))) (Band.height (k:=2855204) (Band.height (k:=2614204) (Band.height (k:=2524204) (na21 1) (na22 1)) (Band.height (k:=2692204) (na23 1) (Band.height (k:=2769204) (na24 1) (na25 1)))) (Band.height (k:=3126204) (Band.height (k:=2945204) (na26 1) (Band.height (k:=3039204) (na27 1) (na28 1))) (Band.height (k:=3219204) (na29 1) (Band.height (k:=3319204) (na3a 1) (na3b 1))))))
 · exact(Band.line (x:=5500) (Band.height (k:=2794204) (Band.height (k:=2554204) (Band.height (k:=2478204) (Band.height (k:=2424204) (na2L 2) (na2S 2)) (Band.height (k:=2516204) (na20 2) (na2M 2))) (Band.height (k:=2669204) (Band.height (k:=2618204) (na2N 2) (na2O 2)) (Band.height (k:=2729204) (na2P 2) (na2Q 2)))) (Band.height (k:=3082204) (Band.height (k:=2934204) (Band.height (k:=2863204) (na2R 2) (na2T 2)) (Band.height (k:=3004204) (na2U 2) (na2V 2))) (Band.height (k:=3281204) (Band.height (k:=3178204) (na2W 2) (na2X 2)) (Band.height (k:=3369204) (na2Y 2) (na2Z 2))))) (Band.height (k:=2855204) (Band.height (k:=2614204) (Band.height (k:=2524204) (na21 2) (na22 2)) (Band.height (k:=2692204) (na23 2) (Band.height (k:=2769204) (na24 2) (na25 2)))) (Band.height (k:=3126204) (Band.height (k:=2945204) (na26 2) (Band.height (k:=3039204) (na27 2) (na28 2))) (Band.height (k:=3219204) (na29 2) (Band.height (k:=3319204) (na3a 2) (na3b 2))))))
 · exact(Band.line (x:=5500) (Band.height (k:=2794204) (Band.height (k:=2554204) (Band.height (k:=2478204) (Band.height (k:=2424204) (na2L 3) (na2S 3)) (Band.height (k:=2516204) (na20 3) (na2M 3))) (Band.height (k:=2669204) (Band.height (k:=2618204) (na2N 3) (na2O 3)) (Band.height (k:=2729204) (na2P 3) (na2Q 3)))) (Band.height (k:=3082204) (Band.height (k:=2934204) (Band.height (k:=2863204) (na2R 3) (na2T 3)) (Band.height (k:=3004204) (na2U 3) (na2V 3))) (Band.height (k:=3281204) (Band.height (k:=3178204) (na2W 3) (na2X 3)) (Band.height (k:=3369204) (na2Y 3) (na2Z 3))))) (Band.height (k:=2855204) (Band.height (k:=2614204) (Band.height (k:=2524204) (na21 3) (na22 3)) (Band.height (k:=2692204) (na23 3) (Band.height (k:=2769204) (na24 3) (na25 3)))) (Band.height (k:=3126204) (Band.height (k:=2945204) (na26 3) (Band.height (k:=3039204) (na27 3) (na28 3))) (Band.height (k:=3219204) (na29 3) (Band.height (k:=3319204) (na3a 3) (na3b 3))))))
 · exact(Band.line (x:=5500) (Band.height (k:=2794204) (Band.height (k:=2554204) (Band.height (k:=2478204) (Band.height (k:=2424204) (na2L 4) (na2S 4)) (Band.height (k:=2516204) (na20 4) (na2M 4))) (Band.height (k:=2669204) (Band.height (k:=2618204) (na2N 4) (na2O 4)) (Band.height (k:=2729204) (na2P 4) (na2Q 4)))) (Band.height (k:=3082204) (Band.height (k:=2934204) (Band.height (k:=2863204) (na2R 4) (na2T 4)) (Band.height (k:=3004204) (na2U 4) (na2V 4))) (Band.height (k:=3281204) (Band.height (k:=3178204) (na2W 4) (na2X 4)) (Band.height (k:=3369204) (na2Y 4) (na2Z 4))))) (Band.height (k:=2855204) (Band.height (k:=2614204) (Band.height (k:=2524204) (na21 4) (na22 4)) (Band.height (k:=2692204) (na23 4) (Band.height (k:=2769204) (na24 4) (na25 4)))) (Band.height (k:=3126204) (Band.height (k:=2945204) (na26 4) (Band.height (k:=3039204) (na27 4) (na28 4))) (Band.height (k:=3219204) (na29 4) (Band.height (k:=3319204) (na3a 4) (na3b 4))))))
 · exact(Band.line (x:=5500) (Band.height (k:=2794204) (Band.height (k:=2554204) (Band.height (k:=2478204) (Band.height (k:=2424204) (na2L 5) (na2S 5)) (Band.height (k:=2516204) (na20 5) (na2M 5))) (Band.height (k:=2669204) (Band.height (k:=2618204) (na2N 5) (na2O 5)) (Band.height (k:=2729204) (na2P 5) (na2Q 5)))) (Band.height (k:=3082204) (Band.height (k:=2934204) (Band.height (k:=2863204) (na2R 5) (na2T 5)) (Band.height (k:=3004204) (na2U 5) (na2V 5))) (Band.height (k:=3281204) (Band.height (k:=3178204) (na2W 5) (na2X 5)) (Band.height (k:=3369204) (na2Y 5) (na2Z 5))))) (Band.height (k:=2855204) (Band.height (k:=2614204) (Band.height (k:=2524204) (na21 5) (na22 5)) (Band.height (k:=2692204) (na23 5) (Band.height (k:=2769204) (na24 5) (na25 5)))) (Band.height (k:=3126204) (Band.height (k:=2945204) (na26 5) (Band.height (k:=3039204) (na27 5) (na28 5))) (Band.height (k:=3219204) (na29 5) (Band.height (k:=3319204) (na3a 5) (na3b 5))))))
 · exact(Band.line (x:=5500) (Band.height (k:=2794204) (Band.height (k:=2554204) (Band.height (k:=2478204) (Band.height (k:=2424204) (na2L 6) (na2S 6)) (Band.height (k:=2516204) (na20 6) (na2M 6))) (Band.height (k:=2669204) (Band.height (k:=2618204) (na2N 6) (na2O 6)) (Band.height (k:=2729204) (na2P 6) (na2Q 6)))) (Band.height (k:=3082204) (Band.height (k:=2934204) (Band.height (k:=2863204) (na2R 6) (na2T 6)) (Band.height (k:=3004204) (na2U 6) (na2V 6))) (Band.height (k:=3281204) (Band.height (k:=3178204) (na2W 6) (na2X 6)) (Band.height (k:=3369204) (na2Y 6) (na2Z 6))))) (Band.height (k:=2855204) (Band.height (k:=2614204) (Band.height (k:=2524204) (na21 6) (na22 6)) (Band.height (k:=2692204) (na23 6) (Band.height (k:=2769204) (na24 6) (na25 6)))) (Band.height (k:=3126204) (Band.height (k:=2945204) (na26 6) (Band.height (k:=3039204) (na27 6) (na28 6))) (Band.height (k:=3219204) (na29 6) (Band.height (k:=3319204) (na3a 6) (na3b 6))))))
 · exact(Band.line (x:=5500) (Band.height (k:=2794204) (Band.height (k:=2554204) (Band.height (k:=2478204) (Band.height (k:=2424204) (na2L 7) (na2S 7)) (Band.height (k:=2516204) (na20 7) (na2M 7))) (Band.height (k:=2669204) (Band.height (k:=2618204) (na2N 7) (na2O 7)) (Band.height (k:=2729204) (na2P 7) (na2Q 7)))) (Band.height (k:=3082204) (Band.height (k:=2934204) (Band.height (k:=2863204) (na2R 7) (na2T 7)) (Band.height (k:=3004204) (na2U 7) (na2V 7))) (Band.height (k:=3281204) (Band.height (k:=3178204) (na2W 7) (na2X 7)) (Band.height (k:=3369204) (na2Y 7) (na2Z 7))))) (Band.height (k:=2855204) (Band.height (k:=2614204) (Band.height (k:=2524204) (na21 7) (na22 7)) (Band.height (k:=2692204) (na23 7) (Band.height (k:=2769204) (na24 7) (na25 7)))) (Band.height (k:=3126204) (Band.height (k:=2945204) (na26 7) (Band.height (k:=3039204) (na27 7) (na28 7))) (Band.height (k:=3219204) (na29 7) (Band.height (k:=3319204) (na3a 7) (na3b 7))))))
 · exact(Band.line (x:=5500) (Band.height (k:=2794204) (Band.height (k:=2554204) (Band.height (k:=2478204) (Band.height (k:=2424204) (na2L 8) (na2S 8)) (Band.height (k:=2516204) (na20 8) (na2M 8))) (Band.height (k:=2669204) (Band.height (k:=2618204) (na2N 8) (na2O 8)) (Band.height (k:=2729204) (na2P 8) (na2Q 8)))) (Band.height (k:=3082204) (Band.height (k:=2934204) (Band.height (k:=2863204) (na2R 8) (na2T 8)) (Band.height (k:=3004204) (na2U 8) (na2V 8))) (Band.height (k:=3281204) (Band.height (k:=3178204) (na2W 8) (na2X 8)) (Band.height (k:=3369204) (na2Y 8) (na2Z 8))))) (Band.height (k:=2855204) (Band.height (k:=2614204) (Band.height (k:=2524204) (na21 8) (na22 8)) (Band.height (k:=2692204) (na23 8) (Band.height (k:=2769204) (na24 8) (na25 8)))) (Band.height (k:=3126204) (Band.height (k:=2945204) (na26 8) (Band.height (k:=3039204) (na27 8) (na28 8))) (Band.height (k:=3219204) (na29 8) (Band.height (k:=3319204) (na3a 8) (na3b 8))))))
 · exact(Band.line (x:=5500) (Band.height (k:=2794204) (Band.height (k:=2554204) (Band.height (k:=2478204) (Band.height (k:=2424204) (na2L 9) (na2S 9)) (Band.height (k:=2516204) (na20 9) (na2M 9))) (Band.height (k:=2669204) (Band.height (k:=2618204) (na2N 9) (na2O 9)) (Band.height (k:=2729204) (na2P 9) (na2Q 9)))) (Band.height (k:=3082204) (Band.height (k:=2934204) (Band.height (k:=2863204) (na2R 9) (na2T 9)) (Band.height (k:=3004204) (na2U 9) (na2V 9))) (Band.height (k:=3281204) (Band.height (k:=3178204) (na2W 9) (na2X 9)) (Band.height (k:=3369204) (na2Y 9) (na2Z 9))))) (Band.height (k:=2855204) (Band.height (k:=2614204) (Band.height (k:=2524204) (na21 9) (na22 9)) (Band.height (k:=2692204) (na23 9) (Band.height (k:=2769204) (na24 9) (na25 9)))) (Band.height (k:=3126204) (Band.height (k:=2945204) (na26 9) (Band.height (k:=3039204) (na27 9) (na28 9))) (Band.height (k:=3219204) (na29 9) (Band.height (k:=3319204) (na3a 9) (na3b 9))))))
theorem nl7e:ResidualFrom 3 18 9 82944 3463323:=
 RidgePass19.Item.discharge (dep:=3) (conclude (b:=18) (u:=9) (j:=3463323) (q:=82944) (dep:=3) (by decide) (by decide) (by decide) no4l) (by decide)
end Aster71.Contact.GablePass19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace GablePass19
open SlideBounds19
variable{dep gc:ℕ}{cost:ℕ→ℕ}
open Scalar7109.Discs DiscMark18 BoxOrder19
open Rack19 (Linear)
variable{k₁:Type} [Field k₁][CharP k₁ 2130706433]
 {ρ:K →+* k₁}{fam:Family}{P H:Form k₁}{μ:I→ℕ}
 {δ ε α β B:ℕ}
variable{a b d e h i j k l m n p q r s u v w x y N U L W:ℕ}{z:Rule}{row:Lane18}
theorem nab0(h:(20≤b∧b≤23)∧Rack19.NineRate b β δ ε):
  Limit b 9 q β δ ε:=by
 intro k _ _ ρ fam H μ E _ _ _ _ _ hh hb hu hm hl _
 exact Rack19.limitNine E hh hb h.1 hu hm hl h.2
end GablePass19
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 38000
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na3z(gg:ℕ):Band 4 20 9 84513000000000000 2933561 2993560 gg 0 2850:=by
 refine nab6 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1564846,678292,3999999,1215652,3825,0,⟨138818153985366456126487,5756671532589065545305,0⟩⟩,⟨275126996305318929181547499,1151446030,(Aster71.Swell.mesh18 169573 2 1 270313532 37931025 [25243898,11712185,6244292,3724547,2345460,1557073,1076840,775601,572856])⟩⟩ Kq
theorem na3A(gg:ℕ):Band 4 20 9 84513000000000000 2993561 3127560 gg 0 2850:=by
 refine nab6 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1645112,723198,3999999,1273763,3613,0,⟨172058738185571261202308,7457882915731399341519,0⟩⟩,⟨360353169220684868520786235,1225924839,(Aster71.Swell.mesh18 677998 5 1 301511021 88816722 [35066779,11376564,5467361,2964633,1769585])⟩⟩ Kq
theorem na3B(gg:ℕ):Band 4 20 9 84513000000000000 3127561 3198560 gg 0 2850:=by
 refine nab6 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1613846,731349,3999999,1256548,3851,0,⟨170102338171553648957701,7368835090157922540447,0⟩⟩,⟨390882681059777858370086690,1239261399,(Aster71.Swell.mesh18 438809 2 1 348959271 196644737 [27313972,8960148])⟩⟩ Kq
theorem na3C(gg:ℕ):Band 4 20 9 84513000000000000 3198561 3268560 gg 0 2850:=by
 refine nab6 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1594490,736192,3913125,1242659,3788,0,⟨168513347230598208542288,7334104896517125012357,0⟩⟩,⟨392296615557129464754287919,1246649920,(Aster71.Swell.mesh18 441715 2 1 348222836 199094664 [26916136,8765978])⟩⟩ Kq
theorem na3D(gg:ℕ):Band 4 20 9 84513000000000000 3268561 3346560 gg 0 2850:=by
 refine nab6 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1656641,780618,3999999,1292235,3905,0,⟨203036802185860093985532,9063697715872224596430,0⟩⟩,⟨555268054784792368216250207,1320832356,[(390309,502076041),(780618,900777108)]⟩⟩ Kq
theorem na3E(gg:ℕ):Band 4 20 9 84513000000000000 3346561 3442560 gg 0 2850:=by
 refine nab6 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1722329,831143,3999999,1340008,3771,0,⟨245449978122858376977833,11399756779891731892754,0⟩⟩,⟨692312639252030388240376858,1404587629,[(415571,529875269),(831142,956516936)]⟩⟩ Kq
theorem na3F(gg:ℕ):Band 4 20 9 84513000000000000 3442561 3545560 gg 0 2850:=by
 refine nab6 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1646711,822774,3736482,1283452,3615,0,⟨217710290196281113916700,10455992523370107021005,0⟩⟩,⟨638630579452764796890334891,1388889591,[(411387,520302679),(822774,944587149)]⟩⟩ Kq
theorem na3G(gg:ℕ):Band 4 20 9 84513000000000000 3545561 3571343 gg 0 2850:=by
 refine nab6 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1540228,801960,3876092,1226835,4657,0,⟨195260284921847807846372,8065866832060753392287,0⟩⟩,⟨557757661723951051158037190,1354941660,[(400980,510385224),(801960,922448239)]⟩⟩ Kq
theorem na3H(gg:ℕ):Band 4 20 9 84513000000000000 2639900 2688560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1481741,621734,3999999,1354131,13070,5,⟨167315101450346795694056,1441159426465580581097,20624318351759184123116⟩⟩,⟨199245268243152203913075580,1057743695,(Aster71.Swell.mesh18 438871 8 1 244450364 20477466 [11381940,8201405,5622565,3817978,2626930,1849195,1334199,989234,748278,578317,455199,364154,295555,242987])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na3N(gg:ℕ):Band 4 20 9 84513000000000000 2688561 2742560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1414483,595928,3999999,1276998,11531,5,⟨136143051104459244097210,1443564903391458162774,16013745977512465152813⟩⟩,⟨168949310878564631497909286,1014859625,(Aster71.Swell.mesh18 420655 8 1 238985090 19239565 [10810559,7871229,5448516,3728100,2579492,1823114,1319185,980183,742591,574605,452692,362408,294305,242072])⟩⟩ Kq
theorem na3U(gg:ℕ):Band 4 20 9 84513000000000000 2742561 2780560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1421850,603735,3999999,1324192,14091,4,⟨153052160909262850540103,768256743837836622559,16239253483015845666668⟩⟩,⟨176107877456497539688747618,1027770407,(Aster71.Swell.mesh18 532707 10 1 240368861 19634358 [10989307,7970531,5499159,3751812,2589586,1829147,1322477,980100,741802,575582,452493,361084,295097,241805])⟩⟩ Kq
theorem na3I(gg:ℕ):Band 4 20 9 84513000000000000 2780561 2818560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1553864,661809,3999999,1359406,10341,5,⟨187155262646522174455353,2975727767755430963868,19623074505865354797968⟩⟩,⟨248797648801270320368250710,1124191905,(Aster71.Swell.mesh18 467159 8 1 252083145 22500706 [12283720,8700672,5872342,3939400,2686662,1879398,1349914,997610,752788,580737,456461,364760,295788,243006])⟩⟩ Kq
theorem na3J(gg:ℕ):Band 4 20 9 84513000000000000 2818561 2882560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1423241,608859,3999999,1211136,7720,5,⟨122812557560426066803782,2632867672770853762303,11353708366171462054773⟩⟩,⟨180483696055474113721209886,1036228802,(Aster71.Swell.mesh18 590951 11 1 241199763 19900592 [11108098,8036469,5529965,3765104,2597574,1830683,1323283,980171,742601,573130,453144,361771,293682,241489])⟩⟩ Kq
theorem na3K(gg:ℕ):Band 4 20 9 84513000000000000 2882561 2933560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1571555,677391,3999999,1265656,5098,5,⟨156814222394967465721846,5334009709240683262101,10217463016643146135775⟩⟩,⟨268545927358503998500070699,1149987046,(Aster71.Swell.mesh18 239079 4 1 254793290 23320557 [12638223,8889658,5961614,3981572,2705534,1887997,1353739,999180,753271,580703,455120,365448,295388,242612])⟩⟩ Kq
theorem na3L(gg:ℕ):Band 4 20 9 84513000000000000 2933561 2993560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1459124,634388,3999999,1167716,4527,4,⟨116574469969059975779574,4079841229069022382493,5981874399806890839068⟩⟩,⟨211984297549576074012586437,1078515819,(Aster71.Swell.mesh18 158597 2 1 253367837 40479700 [18181191,10483609,6061042,3649567,2311686,1540401,1067950,770527,569803])⟩⟩ Kq
theorem na3M(gg:ℕ):Band 4 20 9 84513000000000000 2993561 3127560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1615226,712664,3999999,1273991,3980,4,⟨170389634470274395279429,6870937393811493502260,7354780065527410150053⟩⟩,⟨326037516436946549454184825,1208407453,(Aster71.Swell.mesh18 89083 1 1 275968328 41874568 [26032841,11571856,6358985,3763130,2360554,1560811,1079107,774376,573258])⟩⟩ Kq
theorem na3O(gg:ℕ):Band 4 20 9 84513000000000000 3127561 3198560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1495017,678474,3999999,1183793,3826,4,⟨133321529582605238841486,5347746866725824274059,6043563391151053876636⟩⟩,⟨292492402512317786586180489,1151446470,(Aster71.Swell.mesh18 203542 1 1 330292416 179986702 [26552388,8855623])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na3P(gg:ℕ):Band 4 20 9 84513000000000000 3198561 3268560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1553411,718452,3999999,1226490,3749,4,⟨158323841785981402147953,6676535733302756571629,6905023933545336582440⟩⟩,⟨357772448932600769009699516,1217714946,(Aster71.Swell.mesh18 431071 2 1 343972852 192723618 [27071586,8897713])⟩⟩ Kq
theorem na3Q(gg:ℕ):Band 4 20 9 84513000000000000 3268561 3346560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1522180,717559,3999999,1200003,3524,4,⟨150674560538096575768744,6494106117016494975713,6467864669537974786451⟩⟩,⟨349643094607777184502655669,1216112321,(Aster71.Swell.mesh18 430535 2 1 344027635 191798136 [27783888,8860175])⟩⟩ Kq
theorem na3R(gg:ℕ):Band 4 20 9 84513000000000000 3346561 3442560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1617764,781096,3999999,1271890,3512,4,⟨197372484566050307021978,8982265442361636433838,8127541643203619270433⟩⟩,⟨543559007437022589986966747,1321476945,[(390548,501942986),(781096,901086742)]⟩⟩ Kq
theorem na3S(gg:ℕ):Band 4 20 9 84513000000000000 3442561 3545560 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1879621,940417,3999999,1465996,3494,4,⟨371900833859024831633870,18414179247420396915935,13896659471587774110151⟩⟩,⟨1080601977774377067427390808,1585830891,[(470208,590181825),(940416,1077209707)]⟩⟩ Kq
theorem na3T(gg:ℕ):Band 4 20 9 84513000000000000 3545561 3571343 gg 2850 3600:=by
 refine nab6 (δ:=3729) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1353522,705052,3999999,1077984,3422,4,⟨115375074234701159426558,5141329774713305172358,5518890396814279413607⟩⟩,⟨339163375233246477023664342,1194755167,[(352526,458285868),(705052,816212470)]⟩⟩ Kq
theorem na3V(gg:ℕ):Band 4 20 9 84513000000000000 2639900 2788560 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=91392) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1493953,635786,3999999,1454338,17963,4,⟨206738918052351710402960,0,24148491649804302550386⟩⟩,⟨226586227716955795052354106,1080982220,(Aster71.Swell.mesh18 834469 7 1 271620744 81943179 [24395858,10901511,5356616,2937929,1762611])⟩⟩ Kq
theorem na3W(gg:ℕ):Band 4 20 9 84513000000000000 2788561 2878560 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=91392) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1538790,666955,3999999,1526028,18529,5,⟨252425084656952244440981,0,35898660886416702847919⟩⟩,⟨257237133911911273763058638,1132619048,(Aster71.Swell.mesh18 250108 3 1 260303113 43703714 [18850283,10843403,6200084,3706488,2337504,1552187,1076961,772378,573286])⟩⟩ Kq
theorem na3X(gg:ℕ):Band 4 20 9 84513000000000000 2878561 2956560 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=91392) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1556895,681799,3999999,1527048,18421,4,⟨265293549797610337289619,0,30303884955193697432104⟩⟩,⟨276844765961743414637770073,1157200822,(Aster71.Swell.mesh18 511349 6 1 263181024 45128881 [19264435,10992488,6249541,3722028,2342862,1554670,1075927,772969,572681])⟩⟩ Kq
theorem na3Y(gg:ℕ):Band 4 20 9 84513000000000000 2956561 3033560 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=91392) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1545338,688492,3960079,1528860,18532,4,⟨270531361074984819847847,0,31040060287492613511914⟩⟩,⟨275781633211824736015967383,1167954323,(Aster71.Swell.mesh18 425245 7 1 254711753 24094253 [12929772,9011495,5993203,3976597,2691574,1870687,1340010,985697,744015,571198,449226,359708,289533,238599])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu1i  : Band 4 20 9 84513000000000000 2639900 2688560 7 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1489591,631967,3816819,1153271,3663,0,309901,7,⟨108947137938513968454178,4430374904850158053516,0⟩⟩,⟨207155327922879074800646440,1073508105,(Aster71.Swell.mesh18 223047 4 1 249072374 16898712 [12815712,11568040,5845731,3763140,2566028,1795077,1289344,952957,719078,554749,434983,349519,282581,232165])⟩⟩ Kq
theorem nu1j  : Band 4 20 9 84513000000000000 2688561 2742560 7 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1497585,636170,3907957,1163444,3928,0,298265,7,⟨112760063587528741577604,4468630552940331459152,0⟩⟩,⟨213027692914848795895279167,1081053453,(Aster71.Swell.mesh18 785857 14 1 249635932 17899101 [13523910,10172457,5673294,3816691,2610312,1828258,1314637,972382,734182,565590,446596,356143,287791,238438])⟩⟩ Kq
theorem nu1k  : Band 4 20 9 84513000000000000 2742561 2780560 7 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1560397,664229,3912576,1214676,4258,0,289832,7,⟨134172302887093646423713,5243652686174307345973,0⟩⟩,⟨250485797440011207222164968,1127664640,(Aster71.Swell.mesh18 293042 5 1 252745913 20435573 [14434274,9096642,5848735,3903971,2654209,1853357,1328293,980481,738140,569850,448744,356542,290969,237034])⟩⟩ Kq
theorem nu1l  : Band 4 20 9 84513000000000000 2639900 2688560 8 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1483228,629969,3848136,1152112,3865,0,314972,8,⟨108540736119754031424316,4298140357769261244145,0⟩⟩,⟨209389721185900789104515456,1070379833,(Aster71.Swell.mesh18 78746 1 1 252500301 36899060 [21759138,10351387,5934656,3558917,2250756,1495988,1037891,746590,553648])⟩⟩ Kq
theorem nu1m  : Band 4 20 9 84513000000000000 2688561 2742560 8 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1601394,684617,3999999,1242007,4133,0,342296,8,⟨148356531269871199163637,5954425389088827702762,0⟩⟩,⟨287600532947662285922872778,1162042598,(Aster71.Swell.mesh18 85577 1 1 268328144 41479020 [23141493,11045441,6282845,3743099,2357670,1562993,1082502,777745,576250])⟩⟩ Kq
theorem nu1n  : Band 4 20 9 84513000000000000 2742561 2780560 8 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1492493,641983,3999999,1158746,3879,0,320979,8,⟨113322885379783293908628,4564888519720603710532,0⟩⟩,⟨223949522113777029901638959,1091200226,(Aster71.Swell.mesh18 481487 6 1 260411894 36312480 [22964058,10821825,6103669,3668899,2322643,1546900,1073158,772278,572858])⟩⟩ Kq
theorem nu1o  : Band 4 20 9 84513000000000000 2639900 2688560 9 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1372652,584308,3640068,1072956,3691,0,292142,9,⟨81325724548393616804026,3163560838249457945524,0⟩⟩,⟨161406370084426890042475619,993229553,(Aster71.Swell.mesh18 438231 4 1 249617765 74591598 [23314332,9958532,4884166,2678200,1605476])⟩⟩ Kq
theorem nu1p  : Band 4 20 9 84513000000000000 2688561 2742560 9 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1467293,626119,3822840,1141049,3871,0,313047,9,⟨105147557694440534571682,4156765524352207939355,0⟩⟩,⟨211533264862330396390535881,1063796563,(Aster71.Swell.mesh18 469589 4 1 265527677 80269035 [25035022,10536845,5149656,2817705,1688115])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu0Z  : Band 4 20 9 84513000000000000 2742561 2780560 0 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1501061,646845,3999999,1159150,3507,0,213920,0,⟨113527117056293091998647,4867357987259464295441,0⟩⟩,⟨237916664121977681978308883,1099262102,(Aster71.Swell.mesh18 363850 3 1 281558432 76491739 [32101100,10952107,5363414,2937599,1759032])⟩⟩ Kq
theorem nu00  : Band 4 20 9 84513000000000000 2639900 2688560 1 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1496964,633743,3999999,1159724,3785,0,211100,1,⟨110629041405762309688133,4486005729053543437544,0⟩⟩,⟨208836875379908843363515482,1077624795,(Aster71.Swell.naa6 21 41331 252450420 8743804 41331 0 1 6964245 0xb4a951f9bb4d3da2491c9f27b6ef3490d581d6be114f1621cafa3d62a8e0d16caab38fccf4800e81d53566f47be1c501db3d829a692b93d2097d4f)⟩⟩ Kq
theorem nu01  : Band 4 20 9 84513000000000000 2688561 2742560 1 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1528133,651827,3999999,1184511,3904,0,217706,1,⟨121733063630973309490059,4961053457767822554414,0⟩⟩,⟨238264544075548213104078372,1107604868,(Aster71.Swell.mesh18 244435 3 1 262941489 37051370 [23366787,10937183,6152433,3692336,2334197,1552388,1078207,773829,574654])⟩⟩ Kq
theorem nu02  : Band 4 20 9 84513000000000000 2742561 2780560 1 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1537693,662166,3999999,1192546,3915,0,220760,1,⟨126761716871402874766913,5233177862839976619735,0⟩⟩,⟨250582136384290402773620495,1124710469,(Aster71.Swell.mesh18 331083 4 1 265070353 37875857 [23823142,11046758,6185647,3703066,2338225,1552794,1075612,775229,573933])⟩⟩ Kq
theorem nu03  : Band 4 20 9 84513000000000000 2639900 2688560 2 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1511935,638875,3999999,1170440,3734,0,215694,2,⟨114492386040073732429852,4674741952726792543334,0⟩⟩,⟨216016156987138166077605775,1086160386,(Aster71.Swell.mesh18 791649 19 1 254748336 8677323 [6724436,6918973,6872882,4126911,2622364,1964590,1488849,1141394,888189,700093,562074,454784,373025,308256,260094,218942,186598,159186,139681,120672])⟩⟩ Kq
theorem nu04  : Band 4 20 9 84513000000000000 2688561 2742560 2 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1547055,658582,3992105,1197093,3819,0,223813,2,⟨126782590074858973437247,5228743412212319861455,0⟩⟩,⟨243428814955594372620973327,1118787235,(Aster71.Swell.mesh18 348661 6 1 259968168 17564520 [13322243,12080224,6116725,3926847,2677635,1874234,1347498,994213,751061,580513,454430,363995,295180,242514])⟩⟩ Kq
theorem nu05  : Band 4 20 9 84513000000000000 2742561 2780560 2 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1552738,665539,3999999,1209315,4275,0,222245,2,⟨132781875664674498769828,5252231696615649031348,0⟩⟩,⟨256551134580509931478362805,1130342916,(Aster71.Swell.mesh18 249577 3 1 262333920 41526996 [20804802,10838471,6204477,3711813,2341926,1555578,1079521,774325,574785])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu06  : Band 4 20 9 84513000000000000 2639900 2688560 3 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1513727,638370,3924850,1171955,3736,0,220631,3,⟨114757316869446656400546,4671322580945611507584,0⟩⟩,⟨213022389413501902074612443,1084862276,(Aster71.Swell.naa6 29 30888 250437996 4639900 30888 0 2 7920824 0x5e73cc3f62eec23d5b3605f792c6f4b676c2a901944fb8e8b6b74ccb6bf44889c0ab17836c2d58444604b0ac63ef96e1d8a18b0104570c0b79c12a68ba2727a4650141c7b725a1106c317af84ddd9e7333bb9)⟩⟩ Kq
theorem nu07  : Band 4 20 9 84513000000000000 2688561 2742560 3 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1466436,622089,3776996,1134946,3635,0,214207,3,⟨101917582283087067629933,4174608634277792240210,0⟩⟩,⟨194652066663903277026541912,1056853971,(Aster71.Swell.mesh18 329341 6 1 245478613 16683180 [12650520,11287801,5716631,3713858,2533188,1773599,1275381,941134,711045,549690,430238,344689,279541,229685])⟩⟩ Kq
theorem nu08  : Band 4 20 9 84513000000000000 2742561 2780560 3 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1461584,625023,3999999,1137212,3954,0,212970,3,⟨103573046522411916486377,4116644509783902120109,0⟩⟩,⟨202744622546626689973332637,1063074791,(Aster71.Swell.mesh18 468767 6 1 255379740 36009042 [21432065,10420648,6035350,3642859,2312107,1542437,1071244,771492,572591])⟩⟩ Kq
theorem nu09  : Band 4 20 9 84513000000000000 2639900 2688560 4 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1499994,632414,3890393,1162684,3722,0,225070,4,⟨110992549330782522620238,4498501810573696875064,0⟩⟩,⟨203761226672577615957217465,1074755871,(Aster71.Swell.naa6 42 21559 247159336 2112469 21559 0 2 3912540 0x3473206b4cc30cfb91c0553e598daf02a36ebb177878f7aa515cae6b2e860d1a94f3decf1e1dcb285fe7a27f72dc59d91ee7d69e3ef41d1e1522393a59b0352bb8378270d5c3e22bbd6316155a0fb2aed1db127a6e97d1dd3dff9f3cec9580f7535b70af2c17465a7c60d58bed6f701880ff9)⟩⟩ Kq
theorem nu1a  : Band 4 20 9 84513000000000000 2688561 2742560 4 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1539023,651604,3999999,1191939,3867,0,231737,4,⟨123609550019788990592756,5016535131192644402039,0⟩⟩,⟨232377335029752396454073564,1107286091,(Aster71.Swell.mesh18 467455 11 1 255508736 9218526 [7118768,7331141,6744708,3744586,2653939,1984303,1499292,1148375,892584,702923,563933,456030,373870,309894,259452,219227,186801,160402,138714,120744])⟩⟩ Kq
theorem nu1b  : Band 4 20 9 84513000000000000 2742561 2780560 4 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1518498,648360,3999999,1177832,3877,0,227606,4,⟨119189208196559674338850,4852054540118267603215,0⟩⟩,⟨233755891835266420558593871,1101841093,(Aster71.Swell.mesh18 81045 1 1 262374895 36583513 [23358414,10963602,6137068,3684779,2332099,1550785,1076240,774335,574302])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu1c  : Band 4 20 9 84513000000000000 2639900 2688560 5 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1477099,622089,3824761,1144728,3637,0,235064,5,⟨104168432518061297440000,4223648101327835175745,0⟩⟩,⟨191058548605669769306036332,1057202309,(Aster71.Swell.naa6 42 21207 243527000 2061178 21207 0 2 3822678 0x13e87e1bf599c50676e477e121237442c4df2ed85575edafd1fae2f7baf6d4a06db9ef75b44bff0e248e465389ca62e61c8c75f1fdc25e20423aed8bfa93f356b32638329de08e26d09462291a0449812635ad1e8de0e3d31eb6f4fc688b3abe0ef94fea035d2a119798e602d701d2ba12d45)⟩⟩ Kq
theorem nu1d  : Band 4 20 9 84513000000000000 2688561 2742560 5 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1536978,649753,3999999,1190451,3868,0,243616,5,⟨122765499721658097937778,4962907501679017083571,0⟩⟩,⟨230309181661655786178270041,1104222076,(Aster71.Swell.mesh18 254251 6 1 255100143 9190043 [7096760,7308457,6709016,3729346,2648904,1981897,1497935,1147610,892159,704728,561797,455970,373850,309896,259468,220314,185766,160428,138740,120771])⟩⟩ Kq
theorem nu1e  : Band 4 20 9 84513000000000000 2742561 2780560 5 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1544148,657809,3999999,1196927,3892,0,240065,5,⟨126780314358773201394864,5170327714681258710187,0⟩⟩,⟨242626143642287025276530051,1117547804,(Aster71.Swell.mesh18 928671 16 1 258859448 17876574 [13547616,11636257,5933853,3926919,2680259,1875964,1349002,995463,752082,580288,456163,364558,295646,242904])⟩⟩ Kq
theorem nu1f  : Band 4 20 9 84513000000000000 2639900 2688560 6 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1503431,633368,3861911,1163705,3654,0,266362,6,⟨111540611575754993815350,4540385638771742465284,0⟩⟩,⟨204902627669834131984648202,1076165822,(Aster71.Swell.naa6 42 21592 247527606 2085959 21592 0 2 3871230 0x2076626f7726b10beeb8bee39c7880bf829c216a9c615d2c41be1580d2817207aee8f2f8924798ce96f7ea3836be3a86570c69b5b410cc03911ed002aa8e247debf04cd6f1f859d13261787da5ebac70eef43d5928acfa322ea77f957bfb4a4f47f509ab95966185964325d184648b8610434)⟩⟩ Kq
theorem nu1g  : Band 4 20 9 84513000000000000 2688561 2742560 6 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1537287,649911,3999999,1190756,3873,0,264313,6,⟨122984634312577722849827,4959395335728556336221,0⟩⟩,⟨230555659711014855624271424,1104484172,(Aster71.Swell.mesh18 890095 21 1 255054982 9205757 [7108482,7319955,6692708,3716106,2650921,1981259,1499016,1146742,893201,702743,563847,454958,374903,308854,260531,218191,187895,159362,139816,119695])⟩⟩ Kq
theorem nu1h  : Band 4 20 9 84513000000000000 2742561 2780560 6 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1561162,662060,3912982,1213341,4138,0,257172,6,⟨132813479561169669761680,5254909374410927939301,0⟩⟩,⟨248386734559575506446794813,1124091002,(Aster71.Swell.mesh18 58417 1 1 253558503 19710335 [14481024,9577161,5836638,3900398,2652736,1852061,1329448,979775,739531,570199,447989,357876,290132,238313])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na3w(gg:ℕ):Band 4 20 9 84513000000000000 2780561 2818560 gg 0 2850:=by
 refine nab6 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1496077,628991,3999999,1159604,3717,0,⟨109433125500232868274350,4423394915958468795982,0⟩⟩,⟨199725064248412068820330441,1069781071,(Aster71.Swell.naa6 252 7399 250629320 1216 3699 141 2 154778 0x4127f65f305cce1c16b140ab9353c66644476af17164f94a5ada91f59cb912bfd4186860f756ecac62fe6b017a3fb56f86ac650b56487a25cf744c561a063dbcb4911d9d8ade0027e2180871bc8101abfd51d07eab293473a3c69d3f3391e25565c5a72a020bec0f877aa4138f4aadff2d243a649fdade30ca69444e27f50bb222318875a8a966d906fda94266072b290c42234d5d20cd5335c91febd94ea4c48a8d26309740445d74567e86c3204a794313dd98689e48405c014b8159929fb1f6ffb0fce5354fdb61b67c9a4f9d6ae2936cb2eb609477d53996e9a988d2ad52644b8af996e252be20073c37142f6b9a460b59d5bda1f0bd4a1af73ef680292789b27a7696419a18734c921692cdf39ba0671ed7e32af33ca1290d803b8541b155874b67993f80cda4c4c189da092f854365199563983a22ac6e27f6885cf731a64049c8505ec522990c729a9c338a3dd16f578224800337001979a3712b1a1a41257c8efdf55fa36a53f4f0df524534180a889852249817e3e1db4a04f178fe50b410cea076f2abfdede0d2b8b8a340209da099c33a73ba6fb31fc6251e2f21c37e1e6c3045f683f24fb777fd5fb9b8d616f3559feef95d6b77ebeea215f9c9d6cadf230fa5a8437a23dd18eb2ceaeacd532845fb635800fabc0a2492da5dcc915beea62145467f8e57a5a3955b0e901eac537ec066addab5913b5d89b8a4a57b61bab4831cf81726be63f2d56e2f3f55b31a24f0fe7cf355b2eec2bc6d9)⟩⟩ Kq
theorem na3x(gg:ℕ):Band 4 20 9 84513000000000000 2818561 2882560 gg 0 2850:=by
 refine nab6 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1541446,652968,3999999,1193883,3692,0,⟨125123894655408238507805,5097016486378851461137,0⟩⟩,⟨231961898424658173722245560,1109547684,(Aster71.Swell.naa6 42 22260 257240114 2087065 22260 0 2 3939580 0x44cc517358d64470d4a82a9fb5641741423b9cf6df62803add68e2a69b0bcc965e51a80c27ceca5f46e3f00e093d68ef809e356da52640ed1eeae2bbecda53d7864dec0c36ca6ce9d4aeb71d4b62be3acc2ec6071d9c9aef869cfc38a093cea3362bae15d55c7cebac8c8cded4c9b92c29c00)⟩⟩ Kq
theorem na3y(gg:ℕ):Band 4 20 9 84513000000000000 2882561 2933560 gg 0 2850:=by
 refine nab6 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1550809,665027,3999999,1204112,3829,0,⟨131617122105206486944365,5366966901009235554572,0⟩⟩,⟨252613569275247565041655612,1129489439,(Aster71.Swell.mesh18 645467 11 1 261425453 17791509 [13492849,12224330,6161091,3944985,2689664,1879714,1350565,996008,752154,579087,456984,364299,295389,242661])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na3Z(gg:ℕ):Band 4 20 9 84513000000000000 3033561 3119560 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=91392) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1519892,683628,3999999,1487689,17892,3,⟨253961976044104014310498,656529951612087,21921183969495949551042⟩⟩,⟨260364031828455606312821249,1160063096,(Aster71.Swell.naa6 29 33078 249176622 7131166 33078 0 2 9785072 0x89e1e85d26ef194656675bbc7999f76ee83b78d2c3c8edff530ba5f5c735df6c148c03976e9a42dda249dcff63b1a00cc80fe34368f334984bab7d31a037773ff3703e7af0d4ddf9a66a4c4261d7ee918188911)⟩⟩ Kq
theorem na30(gg:ℕ):Band 4 20 9 84513000000000000 3119561 3209560 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=91392) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1546241,711220,3999999,1529195,18510,3,⟨289532520484846243924153,0,25141636167647237303476⟩⟩,⟨302827678527678896173230841,1205739988,(Aster71.Swell.mesh18 627547 10 1 259337184 25247338 [13430426,9281826,6130869,4044776,2725119,1892153,1351409,992694,746411,576307,451330,359070,292785,239441])⟩⟩ Kq
theorem na31(gg:ℕ):Band 4 20 9 84513000000000000 3209561 3303560 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=91392) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1544465,722162,3999999,1513309,18211,2,⟨293897261338803448311892,0,17109902066952422446084⟩⟩,⟨315710708858953305360457355,1223807323,(Aster71.Swell.mesh18 382321 6 1 260926023 25867586 [13682671,9407081,6183698,4067003,2732884,1893314,1351304,991766,746295,575149,449186,359175,290861,238701])⟩⟩ Kq
theorem na32(gg:ℕ):Band 4 20 9 84513000000000000 3303561 3390560 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=91392) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1542446,743058,3999999,1546220,18556,3,⟨325182804784688301745554,0,28001420088842906833241⟩⟩,⟨363407075246383379368814131,1258324219,(Aster71.Swell.mesh18 417970 3 1 295511662 101406474 [26920567,11311459,5395159,2916453,1733830])⟩⟩ Kq
theorem na33(gg:ℕ):Band 4 20 9 84513000000000000 3390561 3483560 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=91392) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1556402,769655,3999999,1564932,18502,3,⟨361103042626336368948491,0,30665843705966819536150⟩⟩,⟨405119344448189231435306105,1302334449,(Aster71.Swell.mesh18 577241 4 1 301425415 106304856 [27483550,11398494,5401588,2910691,1729297])⟩⟩ Kq
theorem na34(gg:ℕ):Band 4 20 9 84513000000000000 3483561 3571343 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=91392) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1561269,801331,3999999,1588864,18986,3,⟨401563160312979496908531,0,34437229936055112895784⟩⟩,⟨491655265433753131839431298,1354719832,(Aster71.Swell.mesh18 240399 1 1 370617731 219923160 [27652044,8838000])⟩⟩ Kq
theorem nu0X  : Band 4 20 9 84513000000000000 2639900 2688560 0 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1506449,639128,3999999,1167068,3865,0,211428,0,⟨113870609872324449459025,4605844105977190725651,0⟩⟩,⟨217625679425911614672834505,1086553359,(Aster71.Swell.mesh18 789511 14 1 254781370 17201483 [13041166,11233252,5811896,3868923,2652652,1861239,1340074,992072,749572,577766,456343,364042,294270,243802])⟩⟩ Kq
theorem nu0Y  : Band 4 20 9 84513000000000000 2688561 2742560 0 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) Kq) ⟨⟨1542242,659894,3999999,1196135,3984,0,218358,0,⟨127093714391289340455107,5177051060985092375723,0⟩⟩,⟨248640616969238253781925390,1120980815,(Aster71.Swell.mesh18 329947 4 1 263851616 38392834 [23170349,10861023,6182126,3703678,2339686,1554219,1076812,776197,574707])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu1q  : Band 4 20 9 84513000000000000 2742561 2780560 9 0 2850:=by
 refine nab2 (δ:=5229) (ε:=0) ?_ (nab0 (by decide+kernel))
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84244228189,88323,292,4935136,213200⟩) (by decide+kernel)) ⟨⟨1527161,654365,3928085,1185533,3961,0,327170,9,⟨123546665791408446743970,4951751535004431000386,0⟩⟩,⟨250589231536733373578697059,1111337426,[(122693,275836976),(245386,359953792),(368080,470361610),(490773,591656059),(613466,718256750),(736160,847756534),(858853,978989642)]⟩⟩ (by decide+kernel)
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem no4n:Low 4 20 9 84513000000000000 2639900 3571343:=by
 apply Band.all
 intro gc hg
 interval_cases gc
 · exact(Band.line (x:=2850) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) nu0X (Band.height (k:=2742560) nu0Y nu0Z)) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3w 0) (na3x 0)) (Band.height (k:=2933560) (na3y 0) (na3z 0)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3A 0) (Band.height (k:=3198560) (na3B 0) (na3C 0))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3D 0) (na3E 0)) (Band.height (k:=3545560) (na3F 0) (na3G 0))))) (Band.line (x:=3600) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) (na3H 0) (Band.height (k:=2742560) (na3N 0) (na3U 0))) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3I 0) (na3J 0)) (Band.height (k:=2933560) (na3K 0) (na3L 0)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3M 0) (Band.height (k:=3198560) (na3O 0) (na3P 0))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3Q 0) (na3R 0)) (Band.height (k:=3545560) (na3S 0) (na3T 0))))) (Band.height (k:=3119560) (Band.height (k:=2878560) (Band.height (k:=2788560) (na3V 0) (na3W 0)) (Band.height (k:=2956560) (na3X 0) (Band.height (k:=3033560) (na3Y 0) (na3Z 0)))) (Band.height (k:=3303560) (Band.height (k:=3209560) (na30 0) (na31 0)) (Band.height (k:=3390560) (na32 0) (Band.height (k:=3483560) (na33 0) (na34 0)))))))
 · exact(Band.line (x:=2850) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) nu00 (Band.height (k:=2742560) nu01 nu02)) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3w 1) (na3x 1)) (Band.height (k:=2933560) (na3y 1) (na3z 1)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3A 1) (Band.height (k:=3198560) (na3B 1) (na3C 1))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3D 1) (na3E 1)) (Band.height (k:=3545560) (na3F 1) (na3G 1))))) (Band.line (x:=3600) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) (na3H 1) (Band.height (k:=2742560) (na3N 1) (na3U 1))) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3I 1) (na3J 1)) (Band.height (k:=2933560) (na3K 1) (na3L 1)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3M 1) (Band.height (k:=3198560) (na3O 1) (na3P 1))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3Q 1) (na3R 1)) (Band.height (k:=3545560) (na3S 1) (na3T 1))))) (Band.height (k:=3119560) (Band.height (k:=2878560) (Band.height (k:=2788560) (na3V 1) (na3W 1)) (Band.height (k:=2956560) (na3X 1) (Band.height (k:=3033560) (na3Y 1) (na3Z 1)))) (Band.height (k:=3303560) (Band.height (k:=3209560) (na30 1) (na31 1)) (Band.height (k:=3390560) (na32 1) (Band.height (k:=3483560) (na33 1) (na34 1)))))))
 · exact(Band.line (x:=2850) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) nu03 (Band.height (k:=2742560) nu04 nu05)) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3w 2) (na3x 2)) (Band.height (k:=2933560) (na3y 2) (na3z 2)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3A 2) (Band.height (k:=3198560) (na3B 2) (na3C 2))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3D 2) (na3E 2)) (Band.height (k:=3545560) (na3F 2) (na3G 2))))) (Band.line (x:=3600) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) (na3H 2) (Band.height (k:=2742560) (na3N 2) (na3U 2))) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3I 2) (na3J 2)) (Band.height (k:=2933560) (na3K 2) (na3L 2)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3M 2) (Band.height (k:=3198560) (na3O 2) (na3P 2))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3Q 2) (na3R 2)) (Band.height (k:=3545560) (na3S 2) (na3T 2))))) (Band.height (k:=3119560) (Band.height (k:=2878560) (Band.height (k:=2788560) (na3V 2) (na3W 2)) (Band.height (k:=2956560) (na3X 2) (Band.height (k:=3033560) (na3Y 2) (na3Z 2)))) (Band.height (k:=3303560) (Band.height (k:=3209560) (na30 2) (na31 2)) (Band.height (k:=3390560) (na32 2) (Band.height (k:=3483560) (na33 2) (na34 2)))))))
 · exact(Band.line (x:=2850) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) nu06 (Band.height (k:=2742560) nu07 nu08)) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3w 3) (na3x 3)) (Band.height (k:=2933560) (na3y 3) (na3z 3)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3A 3) (Band.height (k:=3198560) (na3B 3) (na3C 3))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3D 3) (na3E 3)) (Band.height (k:=3545560) (na3F 3) (na3G 3))))) (Band.line (x:=3600) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) (na3H 3) (Band.height (k:=2742560) (na3N 3) (na3U 3))) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3I 3) (na3J 3)) (Band.height (k:=2933560) (na3K 3) (na3L 3)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3M 3) (Band.height (k:=3198560) (na3O 3) (na3P 3))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3Q 3) (na3R 3)) (Band.height (k:=3545560) (na3S 3) (na3T 3))))) (Band.height (k:=3119560) (Band.height (k:=2878560) (Band.height (k:=2788560) (na3V 3) (na3W 3)) (Band.height (k:=2956560) (na3X 3) (Band.height (k:=3033560) (na3Y 3) (na3Z 3)))) (Band.height (k:=3303560) (Band.height (k:=3209560) (na30 3) (na31 3)) (Band.height (k:=3390560) (na32 3) (Band.height (k:=3483560) (na33 3) (na34 3)))))))
 · exact(Band.line (x:=2850) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) nu09 (Band.height (k:=2742560) nu1a nu1b)) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3w 4) (na3x 4)) (Band.height (k:=2933560) (na3y 4) (na3z 4)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3A 4) (Band.height (k:=3198560) (na3B 4) (na3C 4))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3D 4) (na3E 4)) (Band.height (k:=3545560) (na3F 4) (na3G 4))))) (Band.line (x:=3600) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) (na3H 4) (Band.height (k:=2742560) (na3N 4) (na3U 4))) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3I 4) (na3J 4)) (Band.height (k:=2933560) (na3K 4) (na3L 4)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3M 4) (Band.height (k:=3198560) (na3O 4) (na3P 4))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3Q 4) (na3R 4)) (Band.height (k:=3545560) (na3S 4) (na3T 4))))) (Band.height (k:=3119560) (Band.height (k:=2878560) (Band.height (k:=2788560) (na3V 4) (na3W 4)) (Band.height (k:=2956560) (na3X 4) (Band.height (k:=3033560) (na3Y 4) (na3Z 4)))) (Band.height (k:=3303560) (Band.height (k:=3209560) (na30 4) (na31 4)) (Band.height (k:=3390560) (na32 4) (Band.height (k:=3483560) (na33 4) (na34 4)))))))
 · exact(Band.line (x:=2850) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) nu1c (Band.height (k:=2742560) nu1d nu1e)) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3w 5) (na3x 5)) (Band.height (k:=2933560) (na3y 5) (na3z 5)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3A 5) (Band.height (k:=3198560) (na3B 5) (na3C 5))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3D 5) (na3E 5)) (Band.height (k:=3545560) (na3F 5) (na3G 5))))) (Band.line (x:=3600) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) (na3H 5) (Band.height (k:=2742560) (na3N 5) (na3U 5))) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3I 5) (na3J 5)) (Band.height (k:=2933560) (na3K 5) (na3L 5)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3M 5) (Band.height (k:=3198560) (na3O 5) (na3P 5))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3Q 5) (na3R 5)) (Band.height (k:=3545560) (na3S 5) (na3T 5))))) (Band.height (k:=3119560) (Band.height (k:=2878560) (Band.height (k:=2788560) (na3V 5) (na3W 5)) (Band.height (k:=2956560) (na3X 5) (Band.height (k:=3033560) (na3Y 5) (na3Z 5)))) (Band.height (k:=3303560) (Band.height (k:=3209560) (na30 5) (na31 5)) (Band.height (k:=3390560) (na32 5) (Band.height (k:=3483560) (na33 5) (na34 5)))))))
 · exact(Band.line (x:=2850) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) nu1f (Band.height (k:=2742560) nu1g nu1h)) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3w 6) (na3x 6)) (Band.height (k:=2933560) (na3y 6) (na3z 6)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3A 6) (Band.height (k:=3198560) (na3B 6) (na3C 6))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3D 6) (na3E 6)) (Band.height (k:=3545560) (na3F 6) (na3G 6))))) (Band.line (x:=3600) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) (na3H 6) (Band.height (k:=2742560) (na3N 6) (na3U 6))) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3I 6) (na3J 6)) (Band.height (k:=2933560) (na3K 6) (na3L 6)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3M 6) (Band.height (k:=3198560) (na3O 6) (na3P 6))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3Q 6) (na3R 6)) (Band.height (k:=3545560) (na3S 6) (na3T 6))))) (Band.height (k:=3119560) (Band.height (k:=2878560) (Band.height (k:=2788560) (na3V 6) (na3W 6)) (Band.height (k:=2956560) (na3X 6) (Band.height (k:=3033560) (na3Y 6) (na3Z 6)))) (Band.height (k:=3303560) (Band.height (k:=3209560) (na30 6) (na31 6)) (Band.height (k:=3390560) (na32 6) (Band.height (k:=3483560) (na33 6) (na34 6)))))))
 · exact(Band.line (x:=2850) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) nu1i (Band.height (k:=2742560) nu1j nu1k)) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3w 7) (na3x 7)) (Band.height (k:=2933560) (na3y 7) (na3z 7)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3A 7) (Band.height (k:=3198560) (na3B 7) (na3C 7))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3D 7) (na3E 7)) (Band.height (k:=3545560) (na3F 7) (na3G 7))))) (Band.line (x:=3600) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) (na3H 7) (Band.height (k:=2742560) (na3N 7) (na3U 7))) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3I 7) (na3J 7)) (Band.height (k:=2933560) (na3K 7) (na3L 7)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3M 7) (Band.height (k:=3198560) (na3O 7) (na3P 7))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3Q 7) (na3R 7)) (Band.height (k:=3545560) (na3S 7) (na3T 7))))) (Band.height (k:=3119560) (Band.height (k:=2878560) (Band.height (k:=2788560) (na3V 7) (na3W 7)) (Band.height (k:=2956560) (na3X 7) (Band.height (k:=3033560) (na3Y 7) (na3Z 7)))) (Band.height (k:=3303560) (Band.height (k:=3209560) (na30 7) (na31 7)) (Band.height (k:=3390560) (na32 7) (Band.height (k:=3483560) (na33 7) (na34 7)))))))
 · exact(Band.line (x:=2850) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) nu1l (Band.height (k:=2742560) nu1m nu1n)) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3w 8) (na3x 8)) (Band.height (k:=2933560) (na3y 8) (na3z 8)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3A 8) (Band.height (k:=3198560) (na3B 8) (na3C 8))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3D 8) (na3E 8)) (Band.height (k:=3545560) (na3F 8) (na3G 8))))) (Band.line (x:=3600) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) (na3H 8) (Band.height (k:=2742560) (na3N 8) (na3U 8))) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3I 8) (na3J 8)) (Band.height (k:=2933560) (na3K 8) (na3L 8)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3M 8) (Band.height (k:=3198560) (na3O 8) (na3P 8))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3Q 8) (na3R 8)) (Band.height (k:=3545560) (na3S 8) (na3T 8))))) (Band.height (k:=3119560) (Band.height (k:=2878560) (Band.height (k:=2788560) (na3V 8) (na3W 8)) (Band.height (k:=2956560) (na3X 8) (Band.height (k:=3033560) (na3Y 8) (na3Z 8)))) (Band.height (k:=3303560) (Band.height (k:=3209560) (na30 8) (na31 8)) (Band.height (k:=3390560) (na32 8) (Band.height (k:=3483560) (na33 8) (na34 8)))))))
 · exact(Band.line (x:=2850) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) nu1o (Band.height (k:=2742560) nu1p nu1q)) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3w 9) (na3x 9)) (Band.height (k:=2933560) (na3y 9) (na3z 9)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3A 9) (Band.height (k:=3198560) (na3B 9) (na3C 9))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3D 9) (na3E 9)) (Band.height (k:=3545560) (na3F 9) (na3G 9))))) (Band.line (x:=3600) (Band.height (k:=2993560) (Band.height (k:=2780560) (Band.height (k:=2688560) (na3H 9) (Band.height (k:=2742560) (na3N 9) (na3U 9))) (Band.height (k:=2882560) (Band.height (k:=2818560) (na3I 9) (na3J 9)) (Band.height (k:=2933560) (na3K 9) (na3L 9)))) (Band.height (k:=3268560) (Band.height (k:=3127560) (na3M 9) (Band.height (k:=3198560) (na3O 9) (na3P 9))) (Band.height (k:=3442560) (Band.height (k:=3346560) (na3Q 9) (na3R 9)) (Band.height (k:=3545560) (na3S 9) (na3T 9))))) (Band.height (k:=3119560) (Band.height (k:=2878560) (Band.height (k:=2788560) (na3V 9) (na3W 9)) (Band.height (k:=2956560) (na3X 9) (Band.height (k:=3033560) (na3Y 9) (na3Z 9)))) (Band.height (k:=3303560) (Band.height (k:=3209560) (na30 9) (na31 9)) (Band.height (k:=3390560) (na32 9) (Band.height (k:=3483560) (na33 9) (na34 9)))))))
theorem nl7v:ResidualFrom 3 20 9 84513 3571343:=
 RidgePass19.Item.discharge (dep:=4) (conclude (b:=20) (u:=9) (j:=3571343) (q:=84513) (dep:=4) (by decide) (by decide) (by decide) no4n) (by decide)
end Aster71.Contact.GablePass19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 38000
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na35(gg:ℕ):Band 4 21 9 85045000000000000 2912739 2950738 gg 0 2050:=by
 refine nab6 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1502083,642755,3999999,1170339,3929,0,⟨116840295793695217541241,4621761122461089094393,0⟩⟩,⟨219880790138681035629931051,1093598767,(Aster71.Swell.naa6 83 11342 256389463 411995 11342 0 2 1062288 0xa99680337cf8790a6f1d0b0ff5bb060654f62813e7c7c63fca10d204301e300cdd261069968c3f3d7c477f467fb130e7255cb157a756a8a3157a4b9d2483c745dd7aa1e4254a5d3d5a06746100a530ffe23a8bf25511ef1d75b8235391751f9bce796a3baebe8fd702d01f950dd82d4ea11961d83e5b55ade39a513e9ddd83e26058ac7fa1ea42ef476546376bdf6c2a0e5d9f8da628b823416c96ac14ee9fe9a3fc189039f3d4966dbb8bbf68522b84423a0a83a1e56a097e96f28bbfd4ac08fbe70e680a3005249dab67b7d64471)⟩⟩ Kq
theorem na36(gg:ℕ):Band 4 21 9 85045000000000000 2950739 3014738 gg 0 2050:=by
 refine nab6 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1560307,673579,3999999,1214812,3944,0,⟨137394642818090404081620,5577969438978086824398,0⟩⟩,⟨264656622516376106177275674,1144728129,(Aster71.Swell.naa6 29 32592 264482915 4887906 32592 0 2 8351034 0x1be3a6ec85fe4cf730185773fe0c1195b56d365ad5980ee3bee3436522e1f813198e2b5a993990784fd3c6f8fb2d31b4a99e806b95e9d3fdb1bf69f72d49c1f1975d963651e3e6f624bcf410070028aaf70451)⟩⟩ Kq
theorem na37(gg:ℕ):Band 4 21 9 85045000000000000 3014739 3065738 gg 0 2050:=by
 refine nab6 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1490520,651254,3999999,1164635,3944,0,⟨118778197533365530072576,4696170026391354050030,0⟩⟩,⟨239909279030795914876872083,1107573780,(Aster71.Swell.mesh18 325627 4 1 267687289 35940422 [23550380,11275440,6275129,3786623,2402775,1600649,1111092,801866,594273])⟩⟩ Kq
theorem na38(gg:ℕ):Band 4 21 9 85045000000000000 3065739 3125738 gg 0 2050:=by
 refine nab6 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1547623,684066,3999999,1209153,4012,0,⟨140346337146257196868898,5679432841405819043302,0⟩⟩,⟨296564134914410111433987180,1161987476,(Aster71.Swell.mesh18 384787 3 1 290597058 86380807 [28865360,11444263,5585649,3053973,1826984])⟩⟩ Kq
theorem na39(gg:ℕ):Band 4 21 9 85045000000000000 3125739 3259738 gg 0 2050:=by
 refine nab6 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1585624,711397,3865177,1234358,3702,0,⟨155878464820379556612471,6726347645132927153259,0⟩⟩,⟨337959657601034642276486204,1206404091,(Aster71.Swell.mesh18 933708 7 1 296993854 88558535 [32899135,11336722,5464925,2968633,1771621])⟩⟩ Kq
theorem na4a(gg:ℕ):Band 4 21 9 85045000000000000 3259739 3330738 gg 0 2050:=by
 refine nab6 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1622835,752320,3999999,1271050,4117,0,⟨185127844023335364696657,7829907688073691711241,0⟩⟩,⟨437126177594981099847454090,1275027720,(Aster71.Swell.mesh18 225696 1 1 359845920 201945829 [28270573,9290288])⟩⟩ Kq
theorem na4b(gg:ℕ):Band 4 21 9 85045000000000000 3330739 3400738 gg 0 2050:=by
 refine nab6 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1576888,745621,3839802,1235253,3929,0,⟨170096985764095536298890,7412705654950927469632,0⟩⟩,⟨471929864935687384093792350,1262755368,[(372810,482645095),(745620,862075170)]⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na4c(gg:ℕ):Band 4 21 9 85045000000000000 3400739 3478738 gg 0 2050:=by
 refine nab6 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1614815,780702,3873684,1266872,4031,0,⟨196237216087211274349621,8572730412220256854227,0⟩⟩,⟨552946401058524771429845886,1321097998,[(390351,502473478),(780702,901057924)]⟩⟩ Kq
theorem na4d(gg:ℕ):Band 4 21 9 85045000000000000 3478739 3574738 gg 0 2050:=by
 refine nab6 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1728934,858963,3999999,1354301,4098,0,⟨267225397021051880185145,12300297342223662783407,0⟩⟩,⟨783842032634542316490026827,1451700320,[(429481,547888486),(858962,988680363)]⟩⟩ Kq
theorem na4e(gg:ℕ):Band 4 21 9 85045000000000000 3574739 3619949 gg 0 2050:=by
 refine nab6 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1529824,788207,3739341,1216939,4486,0,⟨185782387337920838600473,7724675389760671912592,0⟩⟩,⟨538082488637279197023055754,1332358458,[(394103,503413687),(788206,907594587)]⟩⟩ Kq
theorem na4f(gg:ℕ):Band 4 21 9 85045000000000000 2950739 3014738 gg 2050 2500:=by
 refine nab6 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1571227,680475,3999999,1252038,4588,4,⟨153630165399156448357911,5541822217492099583844,7520868757624425279187⟩⟩,⟨269706485689344636929809598,1156158573,(Aster71.Swell.naa6 58 17011 256575363 1340827 17011 0 2 2553750 0x11513eff2fe3cf022311c3905c47cb918430ff8e13b8c6465acc0e8741018cb2fec6c00487a622c5ee4b3d3b392c38cd6e79a187569353f4873067c071bdd23f83d77dcd57cdc0386a8ac937b235da04b30d0e1268500528757ad28112dc302fcd11eac3d8615f8aa118a49f211875ebbe92c4357adc8033108d0d8056f32a7424d1f9a5f0d74c159e9c7cca79b60fca9baeb6b43c6e8dbf9e5b)⟩⟩ Kq
theorem na4g(gg:ℕ):Band 4 21 9 85045000000000000 3014739 3065738 gg 2050 2500:=by
 refine nab6 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1584646,694804,3999999,1258506,4368,4,⟨160145224827813755544910,6052641963026087887325,7533028155777758548772⟩⟩,⟨298979070890808782303127930,1179872709,(Aster71.Swell.mesh18 796981 13 1 266988680 20634957 [15158226,10035568,6142156,4108850,2797721,1954537,1404640,1033726,781167,602382,474381,377070,306557,251807])⟩⟩ Kq
theorem na4h(gg:ℕ):Band 4 21 9 85045000000000000 3065739 3125738 gg 2050 2500:=by
 refine nab6 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1586725,702247,3999999,1252118,4330,2,⟨160884527857997910416779,6202387341112849358703,3846805873730771224915⟩⟩,⟨315169143626691777659950137,1192170941,(Aster71.Swell.mesh18 526685 6 1 275545245 43079477 [23045115,11365571,6477114,3863063,2433734,1615741,1118585,803787,595595])⟩⟩ Kq
theorem na4i(gg:ℕ):Band 4 21 9 85045000000000000 3125739 3190738 gg 2050 2500:=by
 refine nab6 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1584623,710879,3999999,1250702,4258,2,⟨163372217041903747218648,6447070055845455640597,3875529848073613331790⟩⟩,⟨338242064035380264862739703,1206417562,(Aster71.Swell.mesh18 533159 4 1 295474612 92690352 [27957473,11584588,5614263,3059695,1828065])⟩⟩ Kq
theorem na4j(gg:ℕ):Band 4 21 9 85045000000000000 3190739 3259738 gg 2050 2500:=by
 refine nab6 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1600961,730581,3999999,1265558,3937,4,⟨175736898862470487707393,7225367715500808212493,7738428232419901044580⟩⟩,⟨369918709151981189495258067,1239026053,(Aster71.Swell.mesh18 958887 7 1 303514320 92729664 [31928419,11669510,5628325,3058155,1825274])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na4k(gg:ℕ):Band 4 21 9 85045000000000000 3259739 3330738 gg 2050 2500:=by
 refine nab6 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1592456,738971,3999999,1254944,3678,4,⟨175973322514608605807715,7456750992332708312145,7497699205470653272412⟩⟩,⟨407906795742707230863119696,1252853220,(Aster71.Swell.mesh18 221691 1 1 355986284 196879543 [28939946,9263918])⟩⟩ Kq
theorem na4l(gg:ℕ):Band 4 21 9 85045000000000000 3330739 3400738 gg 2050 2500:=by
 refine nab6 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1532160,725090,3999999,1210221,3599,4,⟨156640766029164776864150,6719910644083103297831,6805553664760226728472⟩⟩,⟨372214628742087035946973038,1229680969,(Aster71.Swell.mesh18 217527 1 1 351003931 192315477 [29011807,9201316])⟩⟩ Kq
theorem na4m(gg:ℕ):Band 4 21 9 85045000000000000 3400739 3478738 gg 2050 2500:=by
 refine nab6 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1675163,805431,3999999,1316074,3563,4,⟨225054166500045040972499,10252814889140406180984,9107784335870145698134⟩⟩,⟨629761503470070457275811207,1362999862,[(402715,518540002),(805430,929681009)]⟩⟩ Kq
theorem na4n(gg:ℕ):Band 4 21 9 85045000000000000 3478739 3574738 gg 2050 2500:=by
 refine nab6 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1695574,843814,3598389,1326107,3279,4,⟨246819319090491758579218,11941750757274655644843,9492713195704293337759⟩⟩,⟨721531723520874204202679904,1423993521,[(421907,532482623),(843814,968132083)]⟩⟩ Kq
theorem na4o(gg:ℕ):Band 4 21 9 85045000000000000 3574739 3619949 gg 2050 2500:=by
 refine nab6 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1902377,982123,3999999,1492067,3813,4,⟨419497001154788106425322,20657256316527058912202,16819903370643213694360⟩⟩,⟨1272298409428186065736208741,1655996674,[(491061,615915041),(982122,1124741776)]⟩⟩ Kq
theorem na4p(gg:ℕ):Band 4 21 9 85045000000000000 2771895 2820738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1513098,647138,3999999,1472608,17987,4,⟨220855276989738799513458,0,25552806502197242126857⟩⟩,⟨225624496727258837738620472,1100881545,(Aster71.Swell.naa6 58 16178 247842995 1505949 16178 0 2 2553196 0xfeb21278682c38c80fc05857f5c0de8a9df4248025027c3d9f89aa67bb287b9b6290c83362d305cbd0cbb823d161fbb6e2c893f6db512120cf4eb8ebf13cd8c6f5d3240d67d82de3016c8ad95a2f6e973c32379ad1cbf4eded2eea872df530e756296a7652d70e598ba691b68aabced985623b060cd09f19cf1ca58003c1410a556bf8f4ce5fd2dfcb361eadf49ae6e8fa93500f7b0f0f1bf64)⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na4w(gg:ℕ):Band 4 21 9 85045000000000000 3040239 3065738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1511925,669404,3999999,1453000,17577,2,⟨231733597605404679230409,1067852544537238830,13566741612089347629297⟩⟩,⟨249057504030206970709959783,1137627893,(Aster71.Swell.naa6 42 22820 251353193 3191256 22820 0 2 4885202 0x79916fe88695fcab4fea6a91d6f1729990a8fe3404f1b7c13d5245af583e7769ac7d36e0f9eda0ee09f5039ba4cef613a6d97d0551569f62ee4170469839bb7ec0b7a6e8430d7d8505c7a50389fe47fc33283c8444682aebbb3e7a8a0377e2da5807aa92636a37582a896a4d0b07395d1b765eed)⟩⟩ Kq
theorem na4x(gg:ℕ):Band 4 21 9 85045000000000000 3065739 3125738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1460501,649728,3999999,1273999,9652,3,⟨158203123931454697346403,2578209248463984382891,10193900132369209326558⟩⟩,⟨218820840730117708588150754,1104921390,(Aster71.Swell.naa6 120 7988 246834074 257224 7988 0 2 638326 0x83e33b8481329727bff212aec39e5102b4c74fc8d9a11638b99ee8c127679e90002c4bc69e9058fdc2ade0cabf6932e6fd42be1f62c5461483b900264bcd2a81eba6a2c5db9f462da244dcdc8df4637ebc05e6d14f081a3b69683307eea5933635aafcba3b4a6416119359af34d6a1b9bc5b231537a78495f3665e75897ed52b452d79345517c8366f8e9eb4463a7a043e08b1698e33c271c68b6ca011db8898034350a6bd55e0890ac3e4f6390fa506942622ee94b9b6757b16ada0beafd7ab25b10c836c8bf55cb3d1612cb6517fcd7a55cc2fccb68b46641c7e6b8c2034c6d5f063f6c1859302e16362ad2bfc110e6d772015a5ef08eff664135d22125df774b51c8ab546b774b3f5979d5eb0690b0536515f77f469e526d1783d9071d382e)⟩⟩ Kq
theorem na4y(gg:ℕ):Band 4 21 9 85045000000000000 3125739 3190738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1521024,683056,3999999,1238126,5679,3,⟨153886699122317447928532,4859957979414577874168,6922433236011089857432⟩⟩,⟨269798070175326391940910494,1160207078,(Aster71.Swell.mesh18 356377 8 1 256357929 12808423 [8011578,6469464,4969692,3718899,2761822,2061018,1552729,1188241,922498,726861,580822,470239,385328,320313,266146,225701,192267,165058,142711,124199])⟩⟩ Kq
theorem na4z(gg:ℕ):Band 4 21 9 85045000000000000 3190739 3259738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1579952,719356,3999999,1260445,4821,2,⟨171271031385610865064788,6381356381290502920782,4488147899341189426269⟩⟩,⟨335621341158860206668597676,1220400393,(Aster71.Swell.mesh18 179839 2 1 275552453 47613837 [20710632,11518813,6516907,3871489,2431940,1611801,1113524,801342,591591])⟩⟩ Kq
theorem na4A(gg:ℕ):Band 4 21 9 85045000000000000 3259739 3330738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1558474,722835,3999999,1242488,4227,4,⟨167975905582075665757521,6540046082648758934809,8072559165853302018493⟩⟩,⟨349037222015040313000044006,1226060395,(Aster71.Swell.mesh18 271063 2 1 297854894 94748723 [28446002,11597359,5597874,3044745,1816075])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu16  : Band 4 21 9 85045000000000000 2874739 2912738 2 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1612126,707504,3999999,1290715,4899,5,234188,2,⟨175162762406172293374641,6345274440082307302078,10939755388228583232012⟩⟩,⟨324512504034130069465787618,1200956924,(Aster71.Swell.mesh18 88438 1 1 273903685 46554217 [20166896,11429099,6505349,3877007,2442449,1619341,1121573,805826,597054])⟩⟩ Kq
theorem nu14  : Band 4 21 9 85045000000000000 2912739 2950738 2 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1483707,654271,3999999,1184230,4494,4,216157,2,⟨126257954325082733075202,4565559690992222807480,6396613375446340963752⟩⟩,⟨239909332668879281169434215,1112522801,(Aster71.Swell.mesh18 490703 6 1 263010173 40865229 [19485137,10841937,6281609,3785156,2399860,1599758,1110523,799486,593205])⟩⟩ Kq
theorem nu2B  : Band 4 21 9 85045000000000000 2820739 2874738 2 2500 3600:=by
 refine nab2 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1524340,669466,3927048,1474920,18316,3,209870,2,⟨234861607568962871177143,12750256316679181895,20894444902990374867039⟩⟩,⟨256541832286726776796603859,1137309319,(Aster71.Swell.mesh18 118141 2 1 255577338 22704922 [12413522,8806102,5949441,3996022,2725359,1908840,1370754,1013156,763568,590950,462628,371611,299416,247943])⟩⟩ Kq
theorem nu1A  : Band 4 21 9 85045000000000000 2771895 2820738 3 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1503390,645569,3894288,1170031,3925,0,226451,3,⟨116594143360234742923991,4722330796459953564230,0⟩⟩,⟨223534051250935818490320171,1097556815,(Aster71.Swell.naa6 29 31237 253736781 4797522 31237 0 2 8049974 0x98e06979335649a2e781abcb6a515d358c5777fd28925f9db7c6ae7a88142a1e098d3bb77196f12cccad549608eed2d685bf8357c069528ce746f01ee04b065613d8a3651cfcf60b702374423626931698fec)⟩⟩ Kq
theorem nu1B  : Band 4 21 9 85045000000000000 2820739 2874738 3 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1556828,673093,3999999,1210238,4010,0,236128,3,⟨135967198330131011949084,5491915169032199037072,0⟩⟩,⟨267425463734491748462888668,1143910919,(Aster71.Swell.mesh18 118781 2 1 266955539 18104753 [13729819,11987764,6134592,4049998,2768371,1942008,1396185,1032765,778856,603015,472279,379425,305815,253241])⟩⟩ Kq
theorem nu1C  : Band 4 21 9 85045000000000000 2874739 2912738 3 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1536608,669783,3905083,1202926,4412,0,231127,3,⟨133729519322745068482353,5166884170070042414916,0⟩⟩,⟨264137787736226315012004499,1137741041,(Aster71.Swell.mesh18 502337 6 1 264322355 42248546 [20335892,10939437,6273129,3755842,2371804,1577068,1092914,785894,582639])⟩⟩ Kq
theorem nu17  : Band 4 21 9 85045000000000000 2771895 2820738 3 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1518362,656861,3999999,1315743,9935,4,216667,3,⟨170178746225836555347031,2923698840892813279806,14401476088974806799259⟩⟩,⟨240040151238284931593189572,1116950813,(Aster71.Swell.mesh18 813936 19 1 252445593 12012640 [7584146,6177560,4791543,3616548,2705562,2029050,1538859,1180462,919002,724667,581886,470940,386332,319326,269389,226811,193314,164956,144675,125019])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu19  : Band 4 21 9 85045000000000000 2820739 2874738 3 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1603960,696770,3999999,1320741,6960,4,234208,3,⟨184208628627127015746182,5171562651197996620159,11961020205573466025148⟩⟩,⟨302877976805061499200167880,1183199235,(Aster71.Swell.mesh18 614797 10 1 263625499 23844154 [12968738,9152339,6158293,4120214,2803746,1960294,1407032,1037230,781994,604862,474445,377956,308353,252404])⟩⟩ Kq
theorem nu2a  : Band 4 21 9 85045000000000000 2874739 2912738 3 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1586816,693156,3999999,1257895,4916,2,237270,3,⟨159183880621380715151646,5761008784926403272951,4150697514347209307685⟩⟩,⟨295272941375252058750495329,1177160730,(Aster71.Swell.mesh18 672769 11 1 263182326 23229375 [13339533,9108132,6132870,4105572,2797685,1954487,1403883,1035094,781534,601656,474662,378386,306778,251997])⟩⟩ Kq
theorem nu18  : Band 4 21 9 85045000000000000 2912739 2950738 3 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1581918,696479,3999999,1261843,4761,4,233831,3,⟨162503477383644409226843,5883658759560143339505,8189999824764336788205⟩⟩,⟨304948766811249044120571938,1182626521,(Aster71.Swell.mesh18 522359 6 1 271698503 45282314 [20122612,11308811,6458845,3857362,2432165,1615556,1118854,804174,595991])⟩⟩ Kq
theorem nu2C  : Band 4 21 9 85045000000000000 2820739 2874738 3 2500 3600:=by
 refine nab2 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1518381,665846,3586590,1455736,16699,4,207668,3,⟨225099797892575230062003,625662522393329770956,25151611451057350475900⟩⟩,⟨247339795794799412682724790,1129090620,(Aster71.Swell.mesh18 528760 9 1 244150805 23506348 [12547269,8700264,5761768,3809749,2571545,1785833,1278094,937577,707014,544300,427145,340917,276190,226733])⟩⟩ Kq
theorem nu1D  : Band 4 21 9 85045000000000000 2771895 2820738 4 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1475387,632477,3796450,1148802,3831,0,228262,4,⟨108017996860340652641046,4369246063420193351843,0⟩⟩,⟨206206596138538024607493064,1075185983,(Aster71.Swell.naa6 29 30603 248117037 4705240 30603 0 2 7898404 0x5796b82ccb9de428a1b708ac941509d1b699cc0760a7bd7892b5ea7df9564792a3c64a3d805522241ef9b3d62f586998a96462ad87f9f10d69b3346bf3df377babde03d513821f1fe1b77d8c32d4bca354055)⟩⟩ Kq
theorem nu1E  : Band 4 21 9 85045000000000000 2820739 2874738 4 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1556700,671022,3999999,1210144,4010,0,241951,4,⟨135360327035978861879941,5441912717284946973792,0⟩⟩,⟨261920327910113499246735681,1140492335,(Aster71.Swell.mesh18 437623 10 1 264037492 9473187 [7317533,7537896,6918060,3853069,2743323,2051691,1552033,1190446,923957,729687,583659,473954,386739,321448,270210,226377,193801,167490,142846,125273])⟩⟩ Kq
theorem nu1F  : Band 4 21 9 85045000000000000 2874739 2912738 4 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1509907,656686,3999999,1177245,4049,0,233048,4,⟨122604794101434481431218,4886631898015822487061,0⟩⟩,⟨247181886373011433386411155,1116625242,(Aster71.Swell.mesh18 328343 4 1 267881615 37250458 [23169681,11038983,6302678,3799273,2409239,1604291,1113310,803313,595265])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu2b  : Band 4 21 9 85045000000000000 2771895 2820738 4 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1539324,664308,3999999,1366324,12320,3,229458,4,⟨190799232032316212527030,2241448498391363615934,13815058145889562635545⟩⟩,⟨251186361892041078493673436,1129334737,(Aster71.Swell.mesh18 303271 7 1 253974405 12216480 [7697470,6257637,4843546,3647929,2726016,2041162,1545504,1186294,921248,728885,581402,473068,386101,320977,269859,226107,194662,165187,144861,124094])⟩⟩ Kq
theorem nu2d  : Band 4 21 9 85045000000000000 2820739 2874738 4 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1558974,675658,3999999,1284226,6476,5,230477,4,⟨164202134725168344860433,4690267122802486397263,12784580716102319924376⟩⟩,⟨270289423109717950299301192,1148154840,(Aster71.Swell.mesh18 476935 8 1 259483286 22779228 [12497262,8893266,6027278,4056102,2772450,1942439,1396755,1032965,779933,601926,473259,378271,306795,252081])⟩⟩ Kq
theorem nu2e  : Band 4 21 9 85045000000000000 2874739 2912738 4 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1591901,694870,3999999,1274424,4833,5,238430,4,⟨165225367689174375941842,5939854821112911858523,10289920891235329564685⟩⟩,⟨298579554946914706922751640,1180011939,(Aster71.Swell.mesh18 61312 1 1 263865122 22994347 [13696574,9129136,6143683,4112052,2799722,1956125,1404850,1035697,781926,602984,473799,378522,306880,252075])⟩⟩ Kq
theorem nu2c  : Band 4 21 9 85045000000000000 2912739 2950738 4 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1605734,712400,3999999,1330467,7581,3,246691,4,⟨196704177280474542048395,5158486879835335459526,10351348550817932441115⟩⟩,⟨329962699347418639915720328,1209016058,(Aster71.Swell.mesh18 89050 1 1 274451165 47233705 [20129677,11470327,6514564,3877267,2440584,1617244,1119724,804300,595819])⟩⟩ Kq
theorem nu2D  : Band 4 21 9 85045000000000000 2820739 2874738 4 2500 3600:=by
 refine nab2 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1560839,682270,3999999,1489178,16809,4,219934,4,⟨247082346896913296175469,820422788331222835292,27317112817917534845440⟩⟩,⟨278330983013577503716162401,1159078301,(Aster71.Swell.mesh18 421402 7 1 260544166 23132150 [12649707,8974835,6064329,4072676,2780409,1944223,1398627,1031992,780672,600452,472801,378901,305326,251717])⟩⟩ Kq
theorem nu1G  : Band 4 21 9 85045000000000000 2771895 2820738 5 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1553279,665293,3999999,1209437,4022,0,253836,5,⟨132580222691487118573791,5355266761361084062824,0⟩⟩,⟨250923421761295011499515266,1131020764,(Aster71.Swell.naa6 42 22680 260711557 2253268 22680 0 2 4163848 0x29aef7ebcfc9def1530c6ea3100398698f7c06a8fc731fa5f13396ba3372a8e9efaf902b8e0a1bf95dcf00f2a9c79e6dd56179fe737493e488f1991ae83a85d74e8e3ed79fc3e32a657c033c60080ef2e5a7a2f7eb5e14e238e0c5a211d5c02d3dc551959ec7562bfb7be47447e1604e325948)⟩⟩ Kq
theorem nu1H  : Band 4 21 9 85045000000000000 2820739 2874738 5 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1559646,670983,3999999,1211982,3990,0,252857,5,⟨135881472170727477974210,5460230860888417808774,0⟩⟩,⟨262548389273216680022958572,1140440134,(Aster71.Swell.mesh18 831435 19 1 264440798 9413980 [7275732,7492600,6997104,3913925,2742896,2052088,1553377,1189856,925259,728949,584904,473115,387940,320536,270322,227539,193892,165422,145057,125332])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu1I  : Band 4 21 9 85045000000000000 2874739 2912738 5 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1548869,672037,3999999,1206553,4089,0,247039,5,⟨134924201247388729003635,5396761321588153881944,0⟩⟩,⟨265160645115685375222799671,1142133479,(Aster71.Swell.mesh18 177892 3 1 265370509 18486653 [14006460,11365684,6012267,4045025,2765208,1938910,1396738,1029686,779113,602434,471829,377996,307668,250860])⟩⟩ Kq
theorem nu2f  : Band 4 21 9 85045000000000000 2771895 2820738 5 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1578572,680510,3999999,1369507,10428,4,244991,5,⟨198471729600618638717667,3327180441703322438032,16873518235099730761682⟩⟩,⟨275646964720149091302845782,1156248158,(Aster71.Swell.mesh18 532573 12 1 257144490 12670787 [7946392,6432794,4954795,3716952,2766148,2066765,1560720,1194888,928399,732990,584187,473969,388509,321976,269535,227716,194013,166578,144041,125368])⟩⟩ Kq
theorem nu2h  : Band 4 21 9 85045000000000000 2820739 2874738 5 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1438889,622030,3999999,1182017,6106,4,225236,5,⟨117641621353819264592863,3337412646565977326106,7506580043225676634882⟩⟩,⟨195513415461157407885556065,1059112802,(Aster71.Swell.mesh18 243403 6 1 245573076 11054446 [7051456,5799962,4545102,3465522,2612879,1974228,1503663,1158908,905144,717571,573737,466708,383365,318261,266802,226739,191409,165390,143115,124641])⟩⟩ Kq
theorem nu2i  : Band 4 21 9 85045000000000000 2874739 2912738 5 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1500267,651714,3999999,1194576,4671,3,230215,5,⟨127700896521682510863510,4542432643155262930388,4939434636152426526457⟩⟩,⟨235334638536755018406325175,1108376313,(Aster71.Swell.mesh18 345025 6 1 255414482 20753357 [12813573,8593430,5873009,3979019,2731097,1920515,1385325,1024551,775332,600015,470234,376909,305835,251385])⟩⟩ Kq
theorem nu2g  : Band 4 21 9 85045000000000000 2912739 2950738 5 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1343249,587667,3999999,1077758,4563,3,207342,5,⟨85269579634440543323666,2870830751075321219461,3545634302551803597740⟩⟩,⟨161017587243418819970666588,1001965876,(Aster71.Swell.mesh18 220375 3 1 247379739 35808663 [16645271,10055050,5977759,3662762,2345821,1573198,1098744,791663,589489])⟩⟩ Kq
theorem nu2E  : Band 4 21 9 85045000000000000 2820739 2874738 5 2500 3600:=by
 refine nab2 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1541291,673626,3999999,1477938,16963,4,226406,5,⟨237880061328399670279138,632234776806928030712,26561555070146940624863⟩⟩,⟨261871843420708369824744385,1144724492,(Aster71.Swell.mesh18 351457 8 1 255385078 12498261 [7848660,6361705,4906647,3685366,2745460,2053909,1550386,1188237,923581,728384,582466,471845,386828,321678,267377,226800,193244,165931,143486,124892])⟩⟩ Kq
theorem nu1J  : Band 4 21 9 85045000000000000 2771895 2820738 6 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1509731,646077,3872754,1175270,3926,0,269856,6,⟨118240913710248133227316,4751042566919194277350,0⟩⟩,⟨223183350256233556469322016,1098281937,(Aster71.Swell.naa6 42 22025 252405647 2210653 22025 0 2 4079134 0x115bdd98b0d9f48656b9f6fbed0db676983710410d04c67eb7de7d640af864890ab3fc629df659955c5379b2484bc5648fbb356a3cb9fcc3df1c73c9cd7d00c3df34f952539e0a504fcc5c37cee0f3ad84bbde9ef889b06231cfcb4bb46c70d2e3714366bf092155ea4c5cb73cc4ba6f7f629e)⟩⟩ Kq
end Aster71.Contact.GablePass19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 38000
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na4B(gg:ℕ):Band 4 21 9 85045000000000000 3330739 3400738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1536479,727481,3999999,1224626,4083,4,⟨163632178394562633261283,6586557189469200642589,7797607418026496102203⟩⟩,⟨376459348717545548707855118,1233648079,(Aster71.Swell.mesh18 218244 1 1 350626719 194281789 [27835148,9205011])⟩⟩ Kq
theorem na4C(gg:ℕ):Band 4 21 9 85045000000000000 3400739 3478738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1517391,732791,3999999,1206048,3816,4,⟨159066007287439347205034,6711008632360732334372,7321788893746958298135⟩⟩,⟨379859801029620486407352154,1242346071,(Aster71.Swell.mesh18 219837 1 1 352157215 196020475 [27928318,9179064])⟩⟩ Kq
theorem na4D(gg:ℕ):Band 4 21 9 85045000000000000 3478739 3574738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1545117,767252,3999999,1224218,3640,4,⟨177955007753963014554636,7845202443222038721790,7943885982623699682856⟩⟩,⟨505758067177758281361487396,1299408270,[(383626,496705012),(767252,887114629)]⟩⟩ Kq
theorem na4E(gg:ℕ):Band 4 21 9 85045000000000000 3574739 3619949 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1580838,813570,3999999,1257872,3904,4,⟨210021337549058092580288,9324264974181308874663,9829820333946848646017⟩⟩,⟨613914312865048764917224604,1376118800,[(406785,522018487),(813570,938110883)]⟩⟩ Kq
theorem na4G(gg:ℕ):Band 4 21 9 85045000000000000 2771895 2920738 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=106142) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1514539,658940,3887822,1489242,18217,4,⟨234005281928592500985729,0,27092209789282997537463⟩⟩,⟨259341796763406387580638130,1119634478,(Aster71.Swell.mesh18 494205 4 1 278515767 85660830 [25096628,11113689,5434062,2973811,1781751])⟩⟩ Kq
theorem na4H(gg:ℕ):Band 4 21 9 85045000000000000 2920739 3010738 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=106142) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1487317,655047,3999999,1483912,17712,5,⟨232320838580768384308830,0,32509658347630067085584⟩⟩,⟨251846395686552265044460585,1113819663,(Aster71.Swell.mesh18 491285 4 1 280273024 84311213 [25168037,11262266,5535440,3037200,1822332])⟩⟩ Kq
theorem na4I(gg:ℕ):Band 4 21 9 85045000000000000 3010739 3088738 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=106142) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1543536,679908,3999999,1548168,18387,5,⟨273026818291966572808493,0,37998916348722517476521⟩⟩,⟨279661410803926322996799126,1155105115,(Aster71.Swell.mesh18 169977 2 1 267658596 44194634 [19218359,11129489,6390138,3830881,2419961,1609611,1114669,803479,593877])⟩⟩ Kq
theorem na4J(gg:ℕ):Band 4 21 9 85045000000000000 3088739 3165738 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=106142) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1517259,689100,3999999,1527190,17968,5,⟨274647668134730924418465,0,37931580930251076760536⟩⟩,⟨285641601658445122745616345,1170171658,(Aster71.Swell.mesh18 172275 2 1 268751126 45176239 [19477756,11202387,6401126,3825973,2412352,1602638,1108940,798916,590261])⟩⟩ Kq
theorem na4K(gg:ℕ):Band 4 21 9 85045000000000000 3165739 3251738 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=106142) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1547392,711795,3999999,1531933,18394,3,⟨292351043906169699529274,0,25163019179400449863956⟩⟩,⟨319137176489079461263174920,1207778750,(Aster71.Swell.mesh18 266923 3 1 273250459 47342490 [20111761,11429230,6479870,3853282,2422135,1604941,1111928,796708,590885])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na4L(gg:ℕ):Band 4 21 9 85045000000000000 3251739 3341738 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=106142) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1533375,720652,3999999,1525143,18131,3,⟨298989468757756451606917,0,25535188084261421051760⟩⟩,⟨340365614603563801211808054,1222353700,(Aster71.Swell.mesh18 540489 4 1 295387106 96019194 [26805719,11561980,5580598,3034212,1811448])⟩⟩ Kq
theorem na4M(gg:ℕ):Band 4 21 9 85045000000000000 3341739 3435738 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=106142) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1547307,745013,3999999,1553439,18509,3,⟨331332329145450781164995,0,28313164799344608832010⟩⟩,⟨377510791897593382771095705,1262660204,(Aster71.Swell.mesh18 977829 7 1 300905585 100433691 [27370441,11655832,5593397,3031543,1806895])⟩⟩ Kq
theorem na4N(gg:ℕ):Band 4 21 9 85045000000000000 3435739 3522738 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=106142) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1530931,758078,3999999,1543614,18212,3,⟨341298811440873965696498,0,28944269582380126270676⟩⟩,⟨422475205550252859773974192,1284190195,(Aster71.Swell.mesh18 682270 3 1 360402279 204310706 [28078537,9178508])⟩⟩ Kq
theorem na4O(gg:ℕ):Band 4 21 9 85045000000000000 3522739 3619949 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=106142) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1560621,798865,3881197,1591260,18888,3,⟨401868932164974435815617,0,34232316102247584193500⟩⟩,⟨498358592004316786959281423,1350982996,(Aster71.Swell.mesh18 718978 3 1 371136670 218601054 [27904459,8949482])⟩⟩ Kq
theorem nu1r  : Band 4 21 9 85045000000000000 2771895 2820738 0 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1498734,648902,3957246,1167842,4004,0,217828,0,⟨116966844080724240842233,4745895231589478962260,0⟩⟩,⟨231285501373567443836535941,1103449445,(Aster71.Swell.mesh18 57256 1 1 259253713 17627199 [13362255,11040785,5856820,3950629,2711108,1904836,1373494,1015524,768345,593474,466911,373383,302953,249004])⟩⟩ Kq
theorem nu1s  : Band 4 21 9 85045000000000000 2820739 2874738 0 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1528089,666517,3999999,1189503,4034,0,225493,0,⟨128365359815797936358803,5191584520310462914621,0⟩⟩,⟨260032889987129808070615976,1132931570,(Aster71.Swell.mesh18 583202 7 1 270498204 37701571 [23817461,11235239,6342497,3814604,2415545,1605979,1116640,801737,596556])⟩⟩ Kq
theorem nu1t  : Band 4 21 9 85045000000000000 2874739 2912738 0 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1543018,681011,3999999,1203961,4192,0,230654,0,⟨136893304879244687205588,5536530474044487550083,0⟩⟩,⟨289077289651071346723125513,1156923429,(Aster71.Swell.mesh18 255379 2 1 288299469 87398783 [27232825,11429221,5580869,3053107,1826867])⟩⟩ Kq
theorem nu1V  : Band 4 21 9 85045000000000000 2771895 2820738 0 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1655149,720365,3999999,1406139,9005,5,228454,0,⟨229697608478825256248136,5054042210827317498273,21425628580995493733962⟩⟩,⟨350101814191176002289112949,1222369182,(Aster71.Swell.mesh18 630319 7 1 276737174 47887106 [20351166,11572897,6561973,3903617,2455287,1625393,1126895,807511,599996])⟩⟩ Kq
theorem nu1X  : Band 4 21 9 85045000000000000 2820739 2874738 0 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1646346,720827,3999999,1343384,6238,5,233306,0,⟨201383363187778293400419,6292119092059572715111,14762454978950594743135⟩⟩,⟨348740923452263939028824288,1223096725,(Aster71.Swell.mesh18 270310 3 1 276652447 47958300 [20364995,11570268,6559069,3900218,2451647,1624502,1125481,806450,598107])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu1Y  : Band 4 21 9 85045000000000000 2874739 2912738 0 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1623854,717439,3999999,1293056,5073,3,237431,0,⟨179663346855175855883892,6539919004824714305052,7014589655011029364461⟩⟩,⟨339323637527896603107727940,1217410838,(Aster71.Swell.mesh18 538079 6 1 275658548 47679630 [20274784,11527053,6537828,3887864,2444964,1621338,1121611,805536,596673])⟩⟩ Kq
theorem nu1W  : Band 4 21 9 85045000000000000 2912739 2950738 0 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1584841,705331,3999999,1263161,4721,4,232832,0,⟨165863329266790337240497,6134001984777593619901,8329325031529403843360⟩⟩,⟨327838103585485581312398423,1197256010,(Aster71.Swell.mesh18 264499 2 1 292962354 92991815 [26511462,11566115,5613735,3061814,1829044])⟩⟩ Kq
theorem nu2z  : Band 4 21 9 85045000000000000 2820739 2874738 0 2500 3600:=by
 refine nab2 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1526170,673379,3999999,1458239,17384,3,209975,0,⟨230500748416474691742454,411054266129299974064,20035942826812778866138⟩⟩,⟨267294981678063433246500985,1144251156,(Aster71.Swell.mesh18 252517 3 1 266187358 43602990 [19034919,11054616,6362442,3818838,2414328,1605654,1115145,800378,594321])⟩⟩ Kq
theorem nu1u  : Band 4 21 9 85045000000000000 2771895 2820738 1 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1507741,651073,3884315,1173521,3954,0,221184,1,⟨118921838282580108665052,4848227266401971034785,0⟩⟩,⟨234149727042485789402939695,1106595340,(Aster71.Swell.mesh18 689371 12 1 257742084 17801927 [13490038,11142420,5842794,3925384,2685625,1882141,1356882,1000440,758158,584478,458567,368494,296972,245993])⟩⟩ Kq
theorem nu1v  : Band 4 21 9 85045000000000000 2820739 2874738 1 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1512283,658607,3999999,1181999,4283,0,223388,1,⟨124611822847791259950698,4853740951607834538623,0⟩⟩,⟨248820736285075651603824636,1119805887,(Aster71.Swell.mesh18 493955 6 1 265886887 39649753 [21163670,10901257,6310834,3800854,2409073,1605582,1114425,802225,595201])⟩⟩ Kq
theorem nu1w  : Band 4 21 9 85045000000000000 2874739 2912738 1 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1511269,662769,3999999,1183890,4389,0,223767,1,⟨126499665896988702024481,4902172733225326743650,0⟩⟩,⟨262388238370149191038653605,1126671427,(Aster71.Swell.mesh18 124269 1 1 282655179 85338466 [25647504,11320126,5555454,3044921,1826064])⟩⟩ Kq
theorem nu1Z  : Band 4 21 9 85045000000000000 2771895 2820738 1 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1447729,627887,3999999,1244667,9001,4,201430,1,⟨138126995698363589663844,2582687323858246159134,11347228786350131615602⟩⟩,⟨204136862021516570874890717,1068817262,(Aster71.Swell.mesh18 221607 4 1 249718139 20437513 [11434377,8290831,5715500,3899743,2691271,1898793,1372220,1018546,771123,596346,468549,376872,305104,250889])⟩⟩ Kq
theorem nu11  : Band 4 21 9 85045000000000000 2820739 2874738 1 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1552491,677648,3999999,1271127,6381,4,221718,1,⟨160037122285643579732161,4741997092899908830694,10024750108401778259808⟩⟩,⟨276676454549776305514655212,1151412228,(Aster71.Swell.mesh18 84706 1 1 267438425 43946830 [19154682,11111794,6389591,3832131,2423600,1610846,1117536,803845,596072])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu12  : Band 4 21 9 85045000000000000 2874739 2912738 1 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1781498,784788,3999999,1424816,5884,3,262440,1,⟨262898187582797599210690,9203940357089462756672,10690234382583739847342⟩⟩,⟨479246444779166174216412106,1329272602,(Aster71.Swell.mesh18 196197 2 1 289908777 54055362 [22105549,12202723,6782883,3986824,2488320,1642442,1131669,812872,599337])⟩⟩ Kq
theorem nu10  : Band 4 21 9 85045000000000000 2912739 2950738 1 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1490026,660597,3999999,1190694,4588,4,218595,1,⟨129974577277513826364265,4687806642034998845098,6680658658764168925810⟩⟩,⟨256450839133157981492058288,1122993038,(Aster71.Swell.mesh18 867033 7 1 281536108 85298368 [25311830,11287536,5539924,3036520,1821052])⟩⟩ Kq
theorem nu2A  : Band 4 21 9 85045000000000000 2820739 2874738 1 2500 3600:=by
 refine nab2 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1603067,704419,3999999,1532888,17432,4,213925,1,⟨278653061298079557630162,887340631661474603858,30989443443535394351016⟩⟩,⟨312178684599188534596707797,1195824923,(Aster71.Swell.mesh18 745855 12 1 264779046 24263202 [13145546,9245337,6198130,4138411,2811515,1960596,1408362,1035772,783376,603067,472652,379423,305619,252955])⟩⟩ Kq
theorem nu1x  : Band 4 21 9 85045000000000000 2771895 2820738 2 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1519147,653723,3977752,1183225,4033,0,224955,2,⟨122241205751613375084057,4930419533801930856969,0⟩⟩,⟨236902363972561264474580123,1111629753,(Aster71.Swell.mesh18 511609 12 1 258597229 9337827 [7205602,7423891,6405720,3641254,2693102,2020769,1531072,1175219,914956,723527,577351,468895,384665,319003,267190,225840,192488,165325,142995,124490])⟩⟩ Kq
theorem nu1y  : Band 4 21 9 85045000000000000 2820739 2874738 2 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1517897,657839,3862662,1179373,3873,0,226449,2,⟨123056918758586496791936,5010948613555531160186,0⟩⟩,⟨242692685022057971909520582,1117666493,(Aster71.Swell.mesh18 696535 12 1 259652417 17715877 [13434160,11812377,5999123,3934585,2685948,1879397,1353386,997040,755136,581879,456361,366633,295400,244658])⟩⟩ Kq
theorem nu1z  : Band 4 21 9 85045000000000000 2874739 2912738 2 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1611466,705721,3999999,1255842,4286,0,244431,2,⟨160376320364506061242442,6482649749896751917816,0⟩⟩,⟨322182305398983147264226762,1198009417,(Aster71.Swell.mesh18 88215 1 1 277219950 42743558 [23752218,11412209,6500262,3875639,2442235,1619472,1121790,806046,597249])⟩⟩ Kq
theorem nu13  : Band 4 21 9 85045000000000000 2771895 2820738 2 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1512938,652011,3999999,1281597,8023,5,211061,2,⟨156576557962879844632930,3492328939726546488684,14314874890770073574890⟩⟩,⟨237188081695152519777237193,1108922217,(Aster71.Swell.mesh18 172591 3 1 254869899 21595611 [11967657,8597204,5878003,3983526,2734767,1923388,1388569,1025278,776687,601089,471096,377611,307483,250794])⟩⟩ Kq
theorem nu15  : Band 4 21 9 85045000000000000 2820739 2874738 2 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1531691,667607,3999999,1240681,5318,5,219631,2,⟨146455423455640113717246,4833281306712530868233,10058413147519182013708⟩⟩,⟨256496781023470075574523155,1134746486,(Aster71.Swell.mesh18 883597 15 1 257687344 22393842 [12322055,8791834,5974689,4027093,2757997,1932600,1393379,1027479,778643,599258,473142,376336,307198,250489])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu1M  : Band 4 21 9 85045000000000000 2771895 2820738 7 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1512167,651725,3963716,1176277,3945,0,304485,7,⟨120284233466405009781938,4852698092216679723313,0⟩⟩,⟨234251530670798908387932557,1108209662,(Aster71.Swell.mesh18 382534 9 1 258841476 9120114 [7050078,7260832,6712074,3774875,2684061,2013770,1525641,1169990,912568,719838,576197,466099,384246,317795,266176,224981,190686,165757,142450,124014])⟩⟩ Kq
theorem nu1N  : Band 4 21 9 85045000000000000 2820739 2874738 7 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1531008,660061,3943704,1190535,3966,0,307521,7,⟨127182189070494640117373,5059652824383674783532,0⟩⟩,⟨245464984913175088137889878,1121920074,(Aster71.Swell.mesh18 301332 7 1 259738437 9351385 [7221758,7438374,6741261,3754012,2700853,2020463,1528751,1172803,910359,720053,574182,467121,381159,316839,266363,223135,192114,162990,142956,122430])⟩⟩ Kq
theorem nu1O  : Band 4 21 9 85045000000000000 2874739 2912738 7 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1562470,676853,3941292,1221401,4378,0,295652,7,⟨141316600635934362330788,5446597250172813523951,0⟩⟩,⟨271889726683787723826666632,1149758643,(Aster71.Swell.mesh18 418056 7 1 261013639 20410241 [14639036,9411251,6007814,4031378,2750592,1922557,1382643,1019985,771483,593298,467136,374353,301622,248668])⟩⟩ Kq
theorem nu2n  : Band 4 21 9 85045000000000000 2771895 2820738 7 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1584282,684369,3999999,1343160,8879,4,315099,7,⟨189826067147747171670844,4003348192472083661159,14554762557844871541108⟩⟩,⟨284709623830684282659628149,1162642399,(Aster71.Swell.mesh18 905782 15 1 261331936 23205126 [12689512,9000766,6084106,4083997,2788655,1949988,1403797,1034046,782982,602238,475269,377895,308377,251395])⟩⟩ Kq
theorem nu2p  : Band 4 21 9 85045000000000000 2820739 2874738 7 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1534899,664864,3999999,1246698,6064,3,290709,7,⟨147739494950562433587642,4495671342773761969261,6777936149442214986943⟩⟩,⟨251301709776562699695053173,1130233188,(Aster71.Swell.mesh18 563689 13 1 253966245 12238069 [7708065,6264440,4847172,3650348,2724805,2042834,1545235,1183960,922795,727509,582083,470700,387911,320758,267545,228051,193446,165050,144743,125067])⟩⟩ Kq
theorem nu2q  : Band 4 21 9 85045000000000000 2874739 2912738 7 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1605379,701001,3999999,1291866,5400,4,297299,7,⟨174333546110516750788439,5890593338055183284268,9425789578653831977287⟩⟩,⟨308917655988511534994770744,1190190529,(Aster71.Swell.mesh18 61853 1 1 264301469 24072339 [13066015,9203984,6181038,4130394,2808971,1960990,1407530,1037239,782848,603553,474164,378758,307039,252182])⟩⟩ Kq
theorem nu2o  : Band 4 21 9 85045000000000000 2912739 2950738 7 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1589758,693529,3999999,1261200,4921,2,288195,7,⟨160738420366801875561240,5769588211149262833567,4176516085147598648880⟩⟩,⟨296971294102347157148831412,1177788339,(Aster71.Swell.mesh18 611937 10 1 263288720 23253350 [13338308,9112084,6136478,4108312,2796951,1956192,1404413,1035475,780764,603970,473780,377444,307952,252084])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu2G  : Band 4 21 9 85045000000000000 2820739 2874738 7 2500 3600:=by
 refine nab2 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1532748,670065,3999999,1480831,18302,3,296369,7,⟨237888204010210025541369,1207649089535877174,21044725237501240403414⟩⟩,⟨259828302538733041834200032,1138808605,(Aster71.Swell.mesh18 177370 3 1 258091391 22523735 [12378709,8822174,5988194,4035286,2758929,1934693,1393795,1027561,777534,601230,470891,377254,307069,250368])⟩⟩ Kq
theorem nu1P  : Band 4 21 9 85045000000000000 2771895 2820738 8 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1414002,610743,3576787,1100912,3659,0,305359,8,⟨93223292497793994324206,3699847274957430857307,0⟩⟩,⟨185258857602772942256717232,1037609768,(Aster71.Swell.mesh18 458057 6 1 245318289 35013938 [21774546,10166762,5741819,3441111,2174314,1446485,1002649,721142,534727])⟩⟩ Kq
theorem nu1Q  : Band 4 21 9 85045000000000000 2820739 2874738 8 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1431532,618358,3680249,1115627,3753,0,309167,8,⟨98240927049586900859670,3874285993414891456850,0⟩⟩,⟨195259891909135412813967514,1050931847,(Aster71.Swell.mesh18 309179 4 1 249994133 35314772 [21930306,10331215,5864869,3524522,2230682,1483583,1028641,741961,549540])⟩⟩ Kq
theorem nu1R  : Band 4 21 9 85045000000000000 2874739 2912738 8 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1464450,636416,3999999,1146969,4238,0,318196,8,⟨110539601054456118579745,4180127814916136632091,0⟩⟩,⟨219903976927505601314820747,1082968445,(Aster71.Swell.mesh18 79552 1 1 260853662 37822308 [20342196,10648040,6214478,3762053,2393158,1596564,1110391,800085,594018])⟩⟩ Kq
theorem nu2r  : Band 4 21 9 85045000000000000 2771895 2820738 8 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1528853,665493,3999999,1358442,11703,4,332734,8,⟨189732325126864143763176,2403517741926226517476,17558733521429268798712⟩⟩,⟨259975340345997372490521564,1131244584,(Aster71.Swell.mesh18 582306 7 1 264863601 42824536 [18808631,10979922,6339878,3814166,2415716,1606286,1116942,801999,596775])⟩⟩ Kq
theorem nu2t  : Band 4 21 9 85045000000000000 2820739 2874738 8 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1541684,673869,3999999,1298366,8111,4,336922,8,⟨171116017103731732107452,3874598123689018475159,12599908283369099379096⟩⟩,⟨271533676809582421670100051,1145126793,(Aster71.Swell.mesh18 589635 7 1 266572548 43607093 [19047012,11069669,6371710,3825805,2420139,1607970,1117531,802132,596719])⟩⟩ Kq
theorem nu2u  : Band 4 21 9 85045000000000000 2874739 2912738 8 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1585600,691899,3999999,1325498,8169,3,345937,8,⟨187376976853641002770276,4348338300195619380002,10327331817715125183897⟩⟩,⟨300727348705221079434002479,1175079701,(Aster71.Swell.mesh18 259462 3 1 270540892 45255449 [19557577,11266820,6448284,3856918,2433187,1615981,1121292,804293,596956])⟩⟩ Kq
theorem nu2s  : Band 4 21 9 85045000000000000 2912739 2950738 8 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1481621,651020,3999999,1199321,5566,3,325498,8,⟨131211314087053569085073,4082588592410343693141,5850181151795577659164⟩⟩,⟨236917663720981081003586305,1107147991,(Aster71.Swell.mesh18 162755 2 1 261402435 41551331 [18395760,10808579,6269472,3782614,2398955,1599704,1109682,800825,592411])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu2H  : Band 4 21 9 85045000000000000 2820739 2874738 8 2500 3600:=by
 refine nab2 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1502460,662062,3749294,1451054,17859,3,331019,8,⟨223507134105219498746623,0,19704080262947104309516⟩⟩,⟨248703486181357890695187123,1123836431,(Aster71.Swell.mesh18 331031 4 1 256222885 43714127 [18710144,10697711,6088984,3630738,2286862,1516256,1049151,755645,559115])⟩⟩ Kq
theorem nu1S  : Band 4 21 9 85045000000000000 2771895 2820738 9 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1350800,581411,3694263,1060930,3973,0,290693,9,⟨79504636192567496197830,2936592234445402089334,0⟩⟩,⟨161066937101818263960548673,989687734,(Aster71.Swell.mesh18 218029 2 1 253536919 73470225 [22883465,10272170,5088145,2804016,1684471])⟩⟩ Kq
theorem nu1T  : Band 4 21 9 85045000000000000 2820739 2874738 9 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1444593,623131,3770633,1129349,3976,0,311553,9,⟨102796919901322256085455,3944672983957691658382,0⟩⟩,⟨210233822126905488145396241,1059456956,(Aster71.Swell.mesh18 116837 1 1 267147242 79369595 [24850913,10686540,5250584,2879554,1727484])⟩⟩ Kq
theorem nu1U  : Band 4 21 9 85045000000000000 2874739 2912738 9 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1523833,660445,3999999,1191757,4260,0,330210,9,⟨128458409964436412641709,4920912391511398581294,0⟩⟩,⟨264074021542786377646021369,1122890341,(Aster71.Swell.mesh18 371500 3 1 282868621 84371793 [26095939,11323616,5563662,3052194,1829309])⟩⟩ Kq
theorem nu2v  : Band 4 21 9 85045000000000000 2771895 2820738 9 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1508416,655082,3999999,1377237,13391,4,327529,9,⟨192260929653285568579835,1610980975200726430392,19277489329821028230253⟩⟩,⟨255377931028352391977574537,1113971226,(Aster71.Swell.mesh18 859795 7 1 280666390 84224729 [25192117,11284968,5551370,3046358,1828143])⟩⟩ Kq
theorem nu2x  : Band 4 21 9 85045000000000000 2820739 2874738 9 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1480296,646267,3999999,1308453,10826,4,323121,9,⟨166536511200319036819254,2238799039704094089038,14958541464790933378957⟩⟩,⟨241265386828050244014014292,1099296758,(Aster71.Swell.mesh18 121175 1 1 278221836 82765588 [24935387,11215812,5528744,3037107,1823636])⟩⟩ Kq
theorem nu2y  : Band 4 21 9 85045000000000000 2874739 2912738 9 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1486541,649587,3999999,1321337,11679,3,324781,9,⟨172698371014067780984543,1969925689401092952277,12293574569510812667410⟩⟩,⟨245808697126461122267714868,1104804158,(Aster71.Swell.mesh18 243595 2 1 279063680 83334062 [25026872,11238076,5533230,3039759,1823082])⟩⟩ Kq
theorem nu2w  : Band 4 21 9 85045000000000000 2912739 2950738 9 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1480641,651134,3999999,1314268,11415,3,325555,9,⟨171067436016689384665426,2069633903445403487501,12048998003227737990286⟩⟩,⟨246513254515143621872296717,1107331797,(Aster71.Swell.mesh18 610438 5 1 279293912 83637833 [25060162,11238133,5530559,3034583,1822991])⟩⟩ Kq
theorem nu2I  : Band 4 21 9 85045000000000000 2820739 2874738 9 2500 3600:=by
 refine nab2 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1495746,659778,3999999,1459422,17697,4,329877,9,⟨226214611639544902307321,0,25986052344509054282232⟩⟩,⟨258467982808810124603736193,1121666701,(Aster71.Swell.mesh18 371125 3 1 281461605 85125404 [25298216,11289576,5543687,3040310,1821861])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na4F(gg:ℕ):Band 4 21 9 85045000000000000 2874739 2893738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 (by decide+kernel))
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) (by decide+kernel)) ⟨⟨1517493,653709,3999999,1460208,17718,3,⟨222514240411325594583253,192487257086917078,19389591720631778072351⟩⟩,⟨230100422218888716835672452,1111744774,(Aster71.Swell.naa6 392 7428 248593831 21371 2476 747 2 95442 0x8b139f1e7d2496b7c9a312e313f3f2f36fc649cb1fc721b8c11b3ca1e1cb2ab51a812d9554dc30f0af18c301338d9f1460ab8edd9e5413f76dd69c7eedf969a5a8b2e41e84bfcafe6828b770c897dd21ddb0e583b6277b6dfe0370b65d315ce1350461d7ccfa5bcbd1f7ea140e4169fd9a42f02bbc8f059118eaf065667db41574e0473ac703270ff18e8be0d7de5c0633bf19d6d67d1947074cf487cdbdae14df5f12662fde2507203aaab6fd0f45b0fe35d0add23b19ade1422f3a8af50fd0eb261d68c5bba00128a5d894d9c8b2ac58426c23e36c9fc0a419df591834b05b293e5e0b36c6c661cb5a4c39fa17f859f1b18947c6a9e25fe4c27ec7876fcb151f806b817c43b159398ce4ff33aa631a0a95598be89d91055ac903a5762250b36f4032348b1c150632a71420a7c01893f34517da20669526d63898d206d3d57f36f183d84e7258867748f83054399f07a23e0736262261b82811a9581a2b56e0543c59875cff83fdbd74c8fdd93a30cd803c474a3b6ff59607397e56013b94306bf4aca6df1d61b0cf73de99093879d366fa822074f54a3c8e19c035bdc1229cdf48941d0fe9ed13cc3b5cdb994f9c130be337c23a55d66162788422037cf4a47e8d35e49cd34a9379d04eb0ac87689aee02dc1cc9abbb2027d0507b7d970d46835b74912c1eff84068f252137c4527441c373cba5510c9d201fae0c683361bef6b8549fece810fab9e78a539e1787cefd79446e9f338b52a10340fa1721da7d7527a4b0c3b7a7923bb25899cdda4e0ea66e2200b0dbe11b0163e9a33ed520b9d61c587cf9f7da5d376a59f9e55d65f7b52b8cc20ae68597d22624f180e1ab212a3b742c43fb90a694b445c4ec0b396d026a69f89849d8bf1f9663f06b42cbe4461e467408c7e49ac85be2614ae1c42684379eb227c883223df66dc7ded81e1dae4f703a54f27e6685e213f59d0cdeec1685c6c25f79bb8264c846f33a9b4af65f5245127b0d658a99ce015e94fe004ad32e53884fdfbd56e983243d2b0ffb5f474cf66abe780381434d26748c51101af70c1dc933d74f5b532ef8eeceb045dbb2e9015523054276dff26a1ceec620cc0a80ed9950bfc18e4fded198f70dcb342c2559a4cfe17a5bc2aa)⟩⟩ (by decide+kernel)
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na4q(gg:ℕ):Band 4 21 9 85045000000000000 2893739 2912738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1503233,650038,3999999,1449403,17605,3,⟨216675573135757390859688,44928493082098111,18899709932854666207833⟩⟩,⟨225436738859897302018526224,1105623403,(Aster71.Swell.naa6 120 7992 247774290 255783 7992 0 2 636422 0x862f1f6e6ec730979cb86484b83b5c42c7fb890ba7b5b63f2bedecb2522c49235a21640e18ff97eefc01674183a0b8a61258181b009ac47c97a89164da24313c7dfc8aac68de52a0a24ade00b395e68eaf99991389f1181880541e4de83e11b5ccfd411a0b71186db2516f4592e92bafb10bb4afefd898a15e3be2632a1ecc9bc432c710da80eb41018f2b50a3ae50afaf02d5dfcba6ac9e0ab379ae0d07a98c892154a3f65ce81c6d87ed8f4770f3185fe0c871a6a4c39656b4f86a1a6b3287fe1205a50ae5799d51bbcd4cb93aaf123a662ff8aba88a02894637e2afb36c54e3d69579c4899e65a3d595148c896ad82dc8e066804b4c8c0c815945f74c3a6f3c0139b747254e9143775c8f06c1b454ae132e73bf5cebd742cba2042360d8174)⟩⟩ Kq
theorem na4r(gg:ℕ):Band 4 21 9 85045000000000000 2912739 2931738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1506593,653659,3999999,1455460,17692,3,⟨220849230085583131032217,135192848549261860,19277473387435114034691⟩⟩,⟨230129121656824042446942310,1111613980,(Aster71.Swell.naa6 83 11535 248422309 672525 11535 0 2 1312526 0x157ed25b0927f7f9e4c61aafe354504e3559d2f8aabf32a0259efdb01a568d6765d506540f98acf38731b662ae0b84870f634ab8531b63ed0d2d68e6352046b7d614ce4f9e7bd587239716721693b4f82cc7b846c2dd6056340101b359961cbf61e1ac81a49dc030cbbe77f5e80d8bc47a629f3c1d6dbb445f9a0c58ba5a6df05170de6f9822b4b3bfd384efc72b09e00995ebd84c48ba9cb007916bb14337d3bc957bb8aa331049e9dbfa19e3dcb92ae8827502e5c4c58b2a0271f2da22405763f62e39837d428649c05accda10b99a24920)⟩⟩ Kq
theorem na4s(gg:ℕ):Band 4 21 9 85045000000000000 2931739 2950738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1511920,658682,3999999,1463634,17812,3,⟨226660912033412431736636,32226480529508289,19807276215059122655243⟩⟩,⟨236869209176292350757455321,1119928626,(Aster71.Swell.naa6 58 16467 249435806 1555470 16467 0 2 2626496 0x5599e715a0d02b0d1f5bd78b94ec355fcdcff49b9d7d1a3cda67ef2f62feac2af9dfc536ade7b25781d3511f41e31b45574dc038972c7d6be813f26a3b9686cf6c54b7f47fb42e64925fcfa5f6a778dd5e7652af83aee365ebbf506e19608fb24df9f343db7692a498e0ad23163395cbc045d2d4aca9db8eb42f037ac507f0794687243ecf9ce052ff80484ae95d6be9ec56db4a5d9da934c880)⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na4t(gg:ℕ):Band 4 21 9 85045000000000000 2950739 2982738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 (by decide+kernel))
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) (by decide+kernel)) ⟨⟨1517858,663876,3999999,1463058,17404,3,⟨229404633638199561585358,199449741624306719855,19775742044689478872634⟩⟩,⟨240878069560899992969887834,1128528062,(Aster71.Swell.naa6 177 5563 249985677 74581 5563 0 2 306838 0xc6d3f969a9e69b1640a11956ede6e8c324664009da7bc203934bafe1a2d382a032997db6d4e48f7aecec13756b7718874f2e9b0f11010904ae2772e5dd8a237955b626c69dfc9ef9e55939895525984d875ca9b0586a03fa326c6526e0c8259791e72070db80156528544e346cc5ddf5ae8b6b4bbf7f25288b8c421c19e1399453e53607da6498413e97abbfe7d2ffb07c8ab39d8f19c047a410e684288a51cb6e560f20bfa453864836138616822dd03aef5da7f043c9b659449cb3a910ae766d344567ef0eb76081a5eb04e584c91af7f341156cc45f36f0208cd9d66aa8cee42244f5c099a86a005d7f3cf6c73f1b9d7338c727c26cf0b8a8882d33bb34e36ca3bae19f7451a62185c2e7052bc307545b4bd6910b70b1ee8e8aab11fe68171653edc65ced3c47dccf498f89e8eeed5e827e2988d82e4f5b48c73f0e022934983b90a13df92952e3f313236a663e21492dff55b7e6042670e25ce1624c2797a7136baf5dba5f10ffa3a78855f0e644bb0daa869ce575f2725312a0d03837f3bf6f5f857800002917f0b1d9c67b557d474c0)⟩⟩ (by decide+kernel)
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na4u(gg:ℕ):Band 4 21 9 85045000000000000 2982739 3014738 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1451071,636850,3999999,1352494,14195,3,⟨177609667212420144429956,978065665312951355483,14177170254878109426007⟩⟩,⟨204902675790044641416376632,1083623849,(Aster71.Swell.naa6 253 3746 244818288 1713 3746 263 2 142828 0x4ceaa4b37f288a3815469b766081cd44945da9bd54aaa8c104ecca46c34f677d72abb8b2a3d1e74b6d5a3de5313c350ff20f0fa99ddc6d9415e0737d7c658adec8d110491825104f5113aeab77fb6d54b7b351522c5cefdee49186b17cdb11db7107fae99ce4d4ca6f3187f0e6c67fd7ef43708efd8cac3cb059829808b7fe7449b63088671bd63cc0c732f7c08a9daed4540cd5519fc9a3948daf825fb013bab2fffe595c3edee6831dd4aa9e1b26f1a58c025212dad6b2690911ec7cf63aaee08a3a1c7797f211ee2ec1e8867b5226c1d4c689842a28ed2752bde417c56b14d90e621d5f971dcfced96f08c18aadff26707aa22ded5bdce1d6b84b02fa06360d19e43a1cb33f4e434e978c030d98b71c553e6c3afd1065596773c088e52111568b4ac378b9f05b37d2b4c3f93817adea75060542f0cb9856050df0933bc0d71850a5a1369e5777088320eb8203ef5513c11ce214e20812647c9503056efb8db1289c48cbf29bddfbdba125d77b6b5979d598f923f3cc9eb55a3fb81e68856f2b12051061796c27301801cb8c71fd649b23aae55473534db5603090ecf419cf433dea6f8b0af0a3aed2e079bc49834ebd2bc2e639a02656611d54ad74dbe4fa766fd3273ec8f67c940445f3cf7bf9dcd6d30fc9e750a39102ac6410e5818e9517c97cfa396c37fab1504c53befffca5b860f13ef8fb87018a1d8a5c66dfd6b665c0890270cb19320f5bcb996237867c55ea8e2ac9181d476abd4ecc26)⟩⟩ Kq
theorem na4v(gg:ℕ):Band 4 21 9 85045000000000000 3014739 3040238 gg 2500 3600:=by
 refine nab6 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1514635,668936,3999999,1433221,15772,3,⟨221634605867892447627198,821417642286871731070,18193796578821793838770⟩⟩,⟨246768857849223532202446247,1136867011,(Aster71.Swell.naa6 83 11804 250710592 702574 11804 0 2 1361770 0x1b74a47e8af1af15d5ee7a6d23f7cad0c8deaf9a2d4a9aa115f8757b46c13c771dc4428b8407390e71604165f3fbca461c8d31cec70e7a59fabc6bba15bf98e844df1a57830e763fb45669293223252a75152b6e19c09def195b25dc4ab552f40ba1c82995049e4e35c209481deaf5d6a57115c969f879cbf571d2e3e964e15f1bf791b97bdcfc716f404543e6f6017c077dde1500df4d21f65b47ea92e41977d41ca6f5c9c14c3b137b6362a27fe1241d6eb19c396a8b10cc9c479cf8019cd1e846960d61ae3260afe8d877b3993427b92717)⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu1K  : Band 4 21 9 85045000000000000 2820739 2874738 6 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1530277,658150,3999999,1190096,3972,0,268301,6,⟨126319200434064816136417,5028338524302772942445,0⟩⟩,⟨241916046848046948151267021,1119131273,(Aster71.Swell.naa6 29 31845 260320838 4807023 31846 0 1 4094681 0x7edfc3aa6e1bc8c92697b5c92b81ad692239873790ea50e54f4bdd949a9840e186f11e83e105694eb5212cfe1c9560f0837e67d71290add1a102614fca292400c2ba410be343c95ff88b68d827ae09)⟩⟩ Kq
theorem nu1L  : Band 4 21 9 85045000000000000 2874739 2912738 6 0 2050:=by
 refine nab2 (δ:=4779) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1478303,640011,3999999,1161134,4474,0,248663,6,⟨114820478014439647232611,4257986751103370754172,0⟩⟩,⟨220485274453729000850528656,1088963309,(Aster71.Swell.mesh18 112943 2 1 253978721 19414782 [13209532,8545513,5796873,3941629,2712341,1911810,1379159,1022717,772689,599082,469694,377668,304599,252373])⟩⟩ Kq
theorem nu2j  : Band 4 21 9 85045000000000000 2771895 2820738 6 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1536143,662462,3999999,1343767,10703,4,263423,6,⟨182226517453770147658154,2778778296893202337832,15978760357765917712431⟩⟩,⟨248832597060569829456283319,1126273926,(Aster71.Swell.naa6 21 43204 253637378 12163983 43204 0 1 7667114 0x503be5932cfe08935e43762d8962af5e0011485185f4efa914af335287f9cf1e4afa83b458a31cbcda5a48e0d475350bfc9c11cd168e07551082c8e)⟩⟩ Kq
theorem nu2l  : Band 4 21 9 85045000000000000 2820739 2874738 6 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1549509,672123,3999999,1271631,6443,4,260352,6,⟨158578479796059050110289,4584899465034149857152,9970571986740949655700⟩⟩,⟨261460744696197708430431632,1142278200,(Aster71.Swell.mesh18 526009 12 1 255330848 12443985 [7820709,6343738,4896693,3680609,2743621,2052628,1551631,1188869,924291,730100,582102,472421,387336,321069,268819,227143,193548,166195,143721,125099])⟩⟩ Kq
theorem nu2m  : Band 4 21 9 85045000000000000 2874739 2912738 6 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1589351,688903,3999999,1270032,4890,4,261141,6,⟨161642795950220257942055,5743298783121216905845,8158451961296017248404⟩⟩,⟨287423095844469652754432892,1170149018,(Aster71.Swell.mesh18 314499 7 1 259364329 12201916 [8729661,6590407,5012618,3749801,2786242,2076840,1566961,1199466,929503,734181,584859,475375,387653,322042,270597,226618,195022,165436,145039,124213])⟩⟩ Kq
theorem nu2k  : Band 4 21 9 85045000000000000 2912739 2950738 6 2050 2500:=by
 refine nab2 (δ:=3429) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1566730,683204,3999999,1247078,4817,3,260258,6,⟨153103807149749537713175,5458933270719830308524,5900404100574954192056⟩⟩,⟨280503928865435563832823524,1160645279,(Aster71.Swell.mesh18 602827 10 1 261483520 22494197 [13347674,8985181,6072692,4076793,2780977,1947741,1399735,1032769,779137,602958,473126,377018,307662,251886])⟩⟩ Kq
theorem nu2F  : Band 4 21 9 85045000000000000 2820739 2874738 6 2500 3600:=by
 refine nab2 (δ:=129) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨84759387510,88344,323,5454623,213200⟩) Kq) ⟨⟨1513249,661135,3999999,1464274,17305,4,238824,6,⟨225949105766062452479386,337263875641997940882,25663158104780854191901⟩⟩,⟨244079417957921985377119290,1123982880,(Aster71.Swell.mesh18 905467 21 1 252973879 12146782 [7656255,6226206,4820928,3632054,2714877,2033242,1540713,1180111,919980,724380,581469,469437,386903,318889,268986,225375,194041,164657,144405,123697])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem no4o:Low 4 21 9 85045000000000000 2771895 3619949:=by
 apply Band.all
 intro gc hg
 interval_cases gc
 · exact(Band.line (x:=2500) (Band.line (x:=2050) (Band.height (k:=3065738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu1r (Band.height (k:=2874738) nu1s nu1t)) (Band.height (k:=2950738) (na35 0) (Band.height (k:=3014738) (na36 0) (na37 0)))) (Band.height (k:=3330738) (Band.height (k:=3125738) (na38 0) (Band.height (k:=3259738) (na39 0) (na4a 0))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4b 0) (na4c 0)) (Band.height (k:=3574738) (na4d 0) (na4e 0))))) (Band.height (k:=3125738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu1V (Band.height (k:=2874738) nu1X nu1Y)) (Band.height (k:=3014738) (Band.height (k:=2950738) nu1W (na4f 0)) (Band.height (k:=3065738) (na4g 0) (na4h 0)))) (Band.height (k:=3330738) (Band.height (k:=3190738) (na4i 0) (Band.height (k:=3259738) (na4j 0) (na4k 0))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4l 0) (na4m 0)) (Band.height (k:=3574738) (na4n 0) (na4o 0)))))) (Band.line (x:=3600) (Band.height (k:=3040238) (Band.height (k:=2912738) (Band.height (k:=2874738) (Band.height (k:=2820738) (na4p 0) nu2z) (Band.height (k:=2893738) (na4F 0) (na4q 0))) (Band.height (k:=2950738) (Band.height (k:=2931738) (na4r 0) (na4s 0)) (Band.height (k:=2982738) (na4t 0) (Band.height (k:=3014738) (na4u 0) (na4v 0))))) (Band.height (k:=3259738) (Band.height (k:=3125738) (Band.height (k:=3065738) (na4w 0) (na4x 0)) (Band.height (k:=3190738) (na4y 0) (na4z 0))) (Band.height (k:=3400738) (Band.height (k:=3330738) (na4A 0) (na4B 0)) (Band.height (k:=3478738) (na4C 0) (Band.height (k:=3574738) (na4D 0) (na4E 0)))))) (Band.height (k:=3165738) (Band.height (k:=3010738) (Band.height (k:=2920738) (na4G 0) (na4H 0)) (Band.height (k:=3088738) (na4I 0) (na4J 0))) (Band.height (k:=3341738) (Band.height (k:=3251738) (na4K 0) (na4L 0)) (Band.height (k:=3435738) (na4M 0) (Band.height (k:=3522738) (na4N 0) (na4O 0)))))))
 · exact(Band.line (x:=2500) (Band.line (x:=2050) (Band.height (k:=3065738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu1u (Band.height (k:=2874738) nu1v nu1w)) (Band.height (k:=2950738) (na35 1) (Band.height (k:=3014738) (na36 1) (na37 1)))) (Band.height (k:=3330738) (Band.height (k:=3125738) (na38 1) (Band.height (k:=3259738) (na39 1) (na4a 1))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4b 1) (na4c 1)) (Band.height (k:=3574738) (na4d 1) (na4e 1))))) (Band.height (k:=3125738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu1Z (Band.height (k:=2874738) nu11 nu12)) (Band.height (k:=3014738) (Band.height (k:=2950738) nu10 (na4f 1)) (Band.height (k:=3065738) (na4g 1) (na4h 1)))) (Band.height (k:=3330738) (Band.height (k:=3190738) (na4i 1) (Band.height (k:=3259738) (na4j 1) (na4k 1))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4l 1) (na4m 1)) (Band.height (k:=3574738) (na4n 1) (na4o 1)))))) (Band.line (x:=3600) (Band.height (k:=3040238) (Band.height (k:=2912738) (Band.height (k:=2874738) (Band.height (k:=2820738) (na4p 1) nu2A) (Band.height (k:=2893738) (na4F 1) (na4q 1))) (Band.height (k:=2950738) (Band.height (k:=2931738) (na4r 1) (na4s 1)) (Band.height (k:=2982738) (na4t 1) (Band.height (k:=3014738) (na4u 1) (na4v 1))))) (Band.height (k:=3259738) (Band.height (k:=3125738) (Band.height (k:=3065738) (na4w 1) (na4x 1)) (Band.height (k:=3190738) (na4y 1) (na4z 1))) (Band.height (k:=3400738) (Band.height (k:=3330738) (na4A 1) (na4B 1)) (Band.height (k:=3478738) (na4C 1) (Band.height (k:=3574738) (na4D 1) (na4E 1)))))) (Band.height (k:=3165738) (Band.height (k:=3010738) (Band.height (k:=2920738) (na4G 1) (na4H 1)) (Band.height (k:=3088738) (na4I 1) (na4J 1))) (Band.height (k:=3341738) (Band.height (k:=3251738) (na4K 1) (na4L 1)) (Band.height (k:=3435738) (na4M 1) (Band.height (k:=3522738) (na4N 1) (na4O 1)))))))
 · exact(Band.line (x:=2500) (Band.line (x:=2050) (Band.height (k:=3065738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu1x (Band.height (k:=2874738) nu1y nu1z)) (Band.height (k:=2950738) (na35 2) (Band.height (k:=3014738) (na36 2) (na37 2)))) (Band.height (k:=3330738) (Band.height (k:=3125738) (na38 2) (Band.height (k:=3259738) (na39 2) (na4a 2))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4b 2) (na4c 2)) (Band.height (k:=3574738) (na4d 2) (na4e 2))))) (Band.height (k:=3125738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu13 (Band.height (k:=2874738) nu15 nu16)) (Band.height (k:=3014738) (Band.height (k:=2950738) nu14 (na4f 2)) (Band.height (k:=3065738) (na4g 2) (na4h 2)))) (Band.height (k:=3330738) (Band.height (k:=3190738) (na4i 2) (Band.height (k:=3259738) (na4j 2) (na4k 2))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4l 2) (na4m 2)) (Band.height (k:=3574738) (na4n 2) (na4o 2)))))) (Band.line (x:=3600) (Band.height (k:=3040238) (Band.height (k:=2912738) (Band.height (k:=2874738) (Band.height (k:=2820738) (na4p 2) nu2B) (Band.height (k:=2893738) (na4F 2) (na4q 2))) (Band.height (k:=2950738) (Band.height (k:=2931738) (na4r 2) (na4s 2)) (Band.height (k:=2982738) (na4t 2) (Band.height (k:=3014738) (na4u 2) (na4v 2))))) (Band.height (k:=3259738) (Band.height (k:=3125738) (Band.height (k:=3065738) (na4w 2) (na4x 2)) (Band.height (k:=3190738) (na4y 2) (na4z 2))) (Band.height (k:=3400738) (Band.height (k:=3330738) (na4A 2) (na4B 2)) (Band.height (k:=3478738) (na4C 2) (Band.height (k:=3574738) (na4D 2) (na4E 2)))))) (Band.height (k:=3165738) (Band.height (k:=3010738) (Band.height (k:=2920738) (na4G 2) (na4H 2)) (Band.height (k:=3088738) (na4I 2) (na4J 2))) (Band.height (k:=3341738) (Band.height (k:=3251738) (na4K 2) (na4L 2)) (Band.height (k:=3435738) (na4M 2) (Band.height (k:=3522738) (na4N 2) (na4O 2)))))))
 · exact(Band.line (x:=2500) (Band.line (x:=2050) (Band.height (k:=3065738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu1A (Band.height (k:=2874738) nu1B nu1C)) (Band.height (k:=2950738) (na35 3) (Band.height (k:=3014738) (na36 3) (na37 3)))) (Band.height (k:=3330738) (Band.height (k:=3125738) (na38 3) (Band.height (k:=3259738) (na39 3) (na4a 3))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4b 3) (na4c 3)) (Band.height (k:=3574738) (na4d 3) (na4e 3))))) (Band.height (k:=3125738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu17 (Band.height (k:=2874738) nu19 nu2a)) (Band.height (k:=3014738) (Band.height (k:=2950738) nu18 (na4f 3)) (Band.height (k:=3065738) (na4g 3) (na4h 3)))) (Band.height (k:=3330738) (Band.height (k:=3190738) (na4i 3) (Band.height (k:=3259738) (na4j 3) (na4k 3))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4l 3) (na4m 3)) (Band.height (k:=3574738) (na4n 3) (na4o 3)))))) (Band.line (x:=3600) (Band.height (k:=3040238) (Band.height (k:=2912738) (Band.height (k:=2874738) (Band.height (k:=2820738) (na4p 3) nu2C) (Band.height (k:=2893738) (na4F 3) (na4q 3))) (Band.height (k:=2950738) (Band.height (k:=2931738) (na4r 3) (na4s 3)) (Band.height (k:=2982738) (na4t 3) (Band.height (k:=3014738) (na4u 3) (na4v 3))))) (Band.height (k:=3259738) (Band.height (k:=3125738) (Band.height (k:=3065738) (na4w 3) (na4x 3)) (Band.height (k:=3190738) (na4y 3) (na4z 3))) (Band.height (k:=3400738) (Band.height (k:=3330738) (na4A 3) (na4B 3)) (Band.height (k:=3478738) (na4C 3) (Band.height (k:=3574738) (na4D 3) (na4E 3)))))) (Band.height (k:=3165738) (Band.height (k:=3010738) (Band.height (k:=2920738) (na4G 3) (na4H 3)) (Band.height (k:=3088738) (na4I 3) (na4J 3))) (Band.height (k:=3341738) (Band.height (k:=3251738) (na4K 3) (na4L 3)) (Band.height (k:=3435738) (na4M 3) (Band.height (k:=3522738) (na4N 3) (na4O 3)))))))
 · exact(Band.line (x:=2500) (Band.line (x:=2050) (Band.height (k:=3065738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu1D (Band.height (k:=2874738) nu1E nu1F)) (Band.height (k:=2950738) (na35 4) (Band.height (k:=3014738) (na36 4) (na37 4)))) (Band.height (k:=3330738) (Band.height (k:=3125738) (na38 4) (Band.height (k:=3259738) (na39 4) (na4a 4))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4b 4) (na4c 4)) (Band.height (k:=3574738) (na4d 4) (na4e 4))))) (Band.height (k:=3125738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu2b (Band.height (k:=2874738) nu2d nu2e)) (Band.height (k:=3014738) (Band.height (k:=2950738) nu2c (na4f 4)) (Band.height (k:=3065738) (na4g 4) (na4h 4)))) (Band.height (k:=3330738) (Band.height (k:=3190738) (na4i 4) (Band.height (k:=3259738) (na4j 4) (na4k 4))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4l 4) (na4m 4)) (Band.height (k:=3574738) (na4n 4) (na4o 4)))))) (Band.line (x:=3600) (Band.height (k:=3040238) (Band.height (k:=2912738) (Band.height (k:=2874738) (Band.height (k:=2820738) (na4p 4) nu2D) (Band.height (k:=2893738) (na4F 4) (na4q 4))) (Band.height (k:=2950738) (Band.height (k:=2931738) (na4r 4) (na4s 4)) (Band.height (k:=2982738) (na4t 4) (Band.height (k:=3014738) (na4u 4) (na4v 4))))) (Band.height (k:=3259738) (Band.height (k:=3125738) (Band.height (k:=3065738) (na4w 4) (na4x 4)) (Band.height (k:=3190738) (na4y 4) (na4z 4))) (Band.height (k:=3400738) (Band.height (k:=3330738) (na4A 4) (na4B 4)) (Band.height (k:=3478738) (na4C 4) (Band.height (k:=3574738) (na4D 4) (na4E 4)))))) (Band.height (k:=3165738) (Band.height (k:=3010738) (Band.height (k:=2920738) (na4G 4) (na4H 4)) (Band.height (k:=3088738) (na4I 4) (na4J 4))) (Band.height (k:=3341738) (Band.height (k:=3251738) (na4K 4) (na4L 4)) (Band.height (k:=3435738) (na4M 4) (Band.height (k:=3522738) (na4N 4) (na4O 4)))))))
 · exact(Band.line (x:=2500) (Band.line (x:=2050) (Band.height (k:=3065738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu1G (Band.height (k:=2874738) nu1H nu1I)) (Band.height (k:=2950738) (na35 5) (Band.height (k:=3014738) (na36 5) (na37 5)))) (Band.height (k:=3330738) (Band.height (k:=3125738) (na38 5) (Band.height (k:=3259738) (na39 5) (na4a 5))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4b 5) (na4c 5)) (Band.height (k:=3574738) (na4d 5) (na4e 5))))) (Band.height (k:=3125738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu2f (Band.height (k:=2874738) nu2h nu2i)) (Band.height (k:=3014738) (Band.height (k:=2950738) nu2g (na4f 5)) (Band.height (k:=3065738) (na4g 5) (na4h 5)))) (Band.height (k:=3330738) (Band.height (k:=3190738) (na4i 5) (Band.height (k:=3259738) (na4j 5) (na4k 5))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4l 5) (na4m 5)) (Band.height (k:=3574738) (na4n 5) (na4o 5)))))) (Band.line (x:=3600) (Band.height (k:=3040238) (Band.height (k:=2912738) (Band.height (k:=2874738) (Band.height (k:=2820738) (na4p 5) nu2E) (Band.height (k:=2893738) (na4F 5) (na4q 5))) (Band.height (k:=2950738) (Band.height (k:=2931738) (na4r 5) (na4s 5)) (Band.height (k:=2982738) (na4t 5) (Band.height (k:=3014738) (na4u 5) (na4v 5))))) (Band.height (k:=3259738) (Band.height (k:=3125738) (Band.height (k:=3065738) (na4w 5) (na4x 5)) (Band.height (k:=3190738) (na4y 5) (na4z 5))) (Band.height (k:=3400738) (Band.height (k:=3330738) (na4A 5) (na4B 5)) (Band.height (k:=3478738) (na4C 5) (Band.height (k:=3574738) (na4D 5) (na4E 5)))))) (Band.height (k:=3165738) (Band.height (k:=3010738) (Band.height (k:=2920738) (na4G 5) (na4H 5)) (Band.height (k:=3088738) (na4I 5) (na4J 5))) (Band.height (k:=3341738) (Band.height (k:=3251738) (na4K 5) (na4L 5)) (Band.height (k:=3435738) (na4M 5) (Band.height (k:=3522738) (na4N 5) (na4O 5)))))))
 · exact(Band.line (x:=2500) (Band.line (x:=2050) (Band.height (k:=3065738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu1J (Band.height (k:=2874738) nu1K nu1L)) (Band.height (k:=2950738) (na35 6) (Band.height (k:=3014738) (na36 6) (na37 6)))) (Band.height (k:=3330738) (Band.height (k:=3125738) (na38 6) (Band.height (k:=3259738) (na39 6) (na4a 6))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4b 6) (na4c 6)) (Band.height (k:=3574738) (na4d 6) (na4e 6))))) (Band.height (k:=3125738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu2j (Band.height (k:=2874738) nu2l nu2m)) (Band.height (k:=3014738) (Band.height (k:=2950738) nu2k (na4f 6)) (Band.height (k:=3065738) (na4g 6) (na4h 6)))) (Band.height (k:=3330738) (Band.height (k:=3190738) (na4i 6) (Band.height (k:=3259738) (na4j 6) (na4k 6))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4l 6) (na4m 6)) (Band.height (k:=3574738) (na4n 6) (na4o 6)))))) (Band.line (x:=3600) (Band.height (k:=3040238) (Band.height (k:=2912738) (Band.height (k:=2874738) (Band.height (k:=2820738) (na4p 6) nu2F) (Band.height (k:=2893738) (na4F 6) (na4q 6))) (Band.height (k:=2950738) (Band.height (k:=2931738) (na4r 6) (na4s 6)) (Band.height (k:=2982738) (na4t 6) (Band.height (k:=3014738) (na4u 6) (na4v 6))))) (Band.height (k:=3259738) (Band.height (k:=3125738) (Band.height (k:=3065738) (na4w 6) (na4x 6)) (Band.height (k:=3190738) (na4y 6) (na4z 6))) (Band.height (k:=3400738) (Band.height (k:=3330738) (na4A 6) (na4B 6)) (Band.height (k:=3478738) (na4C 6) (Band.height (k:=3574738) (na4D 6) (na4E 6)))))) (Band.height (k:=3165738) (Band.height (k:=3010738) (Band.height (k:=2920738) (na4G 6) (na4H 6)) (Band.height (k:=3088738) (na4I 6) (na4J 6))) (Band.height (k:=3341738) (Band.height (k:=3251738) (na4K 6) (na4L 6)) (Band.height (k:=3435738) (na4M 6) (Band.height (k:=3522738) (na4N 6) (na4O 6)))))))
 · exact(Band.line (x:=2500) (Band.line (x:=2050) (Band.height (k:=3065738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu1M (Band.height (k:=2874738) nu1N nu1O)) (Band.height (k:=2950738) (na35 7) (Band.height (k:=3014738) (na36 7) (na37 7)))) (Band.height (k:=3330738) (Band.height (k:=3125738) (na38 7) (Band.height (k:=3259738) (na39 7) (na4a 7))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4b 7) (na4c 7)) (Band.height (k:=3574738) (na4d 7) (na4e 7))))) (Band.height (k:=3125738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu2n (Band.height (k:=2874738) nu2p nu2q)) (Band.height (k:=3014738) (Band.height (k:=2950738) nu2o (na4f 7)) (Band.height (k:=3065738) (na4g 7) (na4h 7)))) (Band.height (k:=3330738) (Band.height (k:=3190738) (na4i 7) (Band.height (k:=3259738) (na4j 7) (na4k 7))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4l 7) (na4m 7)) (Band.height (k:=3574738) (na4n 7) (na4o 7)))))) (Band.line (x:=3600) (Band.height (k:=3040238) (Band.height (k:=2912738) (Band.height (k:=2874738) (Band.height (k:=2820738) (na4p 7) nu2G) (Band.height (k:=2893738) (na4F 7) (na4q 7))) (Band.height (k:=2950738) (Band.height (k:=2931738) (na4r 7) (na4s 7)) (Band.height (k:=2982738) (na4t 7) (Band.height (k:=3014738) (na4u 7) (na4v 7))))) (Band.height (k:=3259738) (Band.height (k:=3125738) (Band.height (k:=3065738) (na4w 7) (na4x 7)) (Band.height (k:=3190738) (na4y 7) (na4z 7))) (Band.height (k:=3400738) (Band.height (k:=3330738) (na4A 7) (na4B 7)) (Band.height (k:=3478738) (na4C 7) (Band.height (k:=3574738) (na4D 7) (na4E 7)))))) (Band.height (k:=3165738) (Band.height (k:=3010738) (Band.height (k:=2920738) (na4G 7) (na4H 7)) (Band.height (k:=3088738) (na4I 7) (na4J 7))) (Band.height (k:=3341738) (Band.height (k:=3251738) (na4K 7) (na4L 7)) (Band.height (k:=3435738) (na4M 7) (Band.height (k:=3522738) (na4N 7) (na4O 7)))))))
 · exact(Band.line (x:=2500) (Band.line (x:=2050) (Band.height (k:=3065738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu1P (Band.height (k:=2874738) nu1Q nu1R)) (Band.height (k:=2950738) (na35 8) (Band.height (k:=3014738) (na36 8) (na37 8)))) (Band.height (k:=3330738) (Band.height (k:=3125738) (na38 8) (Band.height (k:=3259738) (na39 8) (na4a 8))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4b 8) (na4c 8)) (Band.height (k:=3574738) (na4d 8) (na4e 8))))) (Band.height (k:=3125738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu2r (Band.height (k:=2874738) nu2t nu2u)) (Band.height (k:=3014738) (Band.height (k:=2950738) nu2s (na4f 8)) (Band.height (k:=3065738) (na4g 8) (na4h 8)))) (Band.height (k:=3330738) (Band.height (k:=3190738) (na4i 8) (Band.height (k:=3259738) (na4j 8) (na4k 8))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4l 8) (na4m 8)) (Band.height (k:=3574738) (na4n 8) (na4o 8)))))) (Band.line (x:=3600) (Band.height (k:=3040238) (Band.height (k:=2912738) (Band.height (k:=2874738) (Band.height (k:=2820738) (na4p 8) nu2H) (Band.height (k:=2893738) (na4F 8) (na4q 8))) (Band.height (k:=2950738) (Band.height (k:=2931738) (na4r 8) (na4s 8)) (Band.height (k:=2982738) (na4t 8) (Band.height (k:=3014738) (na4u 8) (na4v 8))))) (Band.height (k:=3259738) (Band.height (k:=3125738) (Band.height (k:=3065738) (na4w 8) (na4x 8)) (Band.height (k:=3190738) (na4y 8) (na4z 8))) (Band.height (k:=3400738) (Band.height (k:=3330738) (na4A 8) (na4B 8)) (Band.height (k:=3478738) (na4C 8) (Band.height (k:=3574738) (na4D 8) (na4E 8)))))) (Band.height (k:=3165738) (Band.height (k:=3010738) (Band.height (k:=2920738) (na4G 8) (na4H 8)) (Band.height (k:=3088738) (na4I 8) (na4J 8))) (Band.height (k:=3341738) (Band.height (k:=3251738) (na4K 8) (na4L 8)) (Band.height (k:=3435738) (na4M 8) (Band.height (k:=3522738) (na4N 8) (na4O 8)))))))
 · exact(Band.line (x:=2500) (Band.line (x:=2050) (Band.height (k:=3065738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu1S (Band.height (k:=2874738) nu1T nu1U)) (Band.height (k:=2950738) (na35 9) (Band.height (k:=3014738) (na36 9) (na37 9)))) (Band.height (k:=3330738) (Band.height (k:=3125738) (na38 9) (Band.height (k:=3259738) (na39 9) (na4a 9))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4b 9) (na4c 9)) (Band.height (k:=3574738) (na4d 9) (na4e 9))))) (Band.height (k:=3125738) (Band.height (k:=2912738) (Band.height (k:=2820738) nu2v (Band.height (k:=2874738) nu2x nu2y)) (Band.height (k:=3014738) (Band.height (k:=2950738) nu2w (na4f 9)) (Band.height (k:=3065738) (na4g 9) (na4h 9)))) (Band.height (k:=3330738) (Band.height (k:=3190738) (na4i 9) (Band.height (k:=3259738) (na4j 9) (na4k 9))) (Band.height (k:=3478738) (Band.height (k:=3400738) (na4l 9) (na4m 9)) (Band.height (k:=3574738) (na4n 9) (na4o 9)))))) (Band.line (x:=3600) (Band.height (k:=3040238) (Band.height (k:=2912738) (Band.height (k:=2874738) (Band.height (k:=2820738) (na4p 9) nu2I) (Band.height (k:=2893738) (na4F 9) (na4q 9))) (Band.height (k:=2950738) (Band.height (k:=2931738) (na4r 9) (na4s 9)) (Band.height (k:=2982738) (na4t 9) (Band.height (k:=3014738) (na4u 9) (na4v 9))))) (Band.height (k:=3259738) (Band.height (k:=3125738) (Band.height (k:=3065738) (na4w 9) (na4x 9)) (Band.height (k:=3190738) (na4y 9) (na4z 9))) (Band.height (k:=3400738) (Band.height (k:=3330738) (na4A 9) (na4B 9)) (Band.height (k:=3478738) (na4C 9) (Band.height (k:=3574738) (na4D 9) (na4E 9)))))) (Band.height (k:=3165738) (Band.height (k:=3010738) (Band.height (k:=2920738) (na4G 9) (na4H 9)) (Band.height (k:=3088738) (na4I 9) (na4J 9))) (Band.height (k:=3341738) (Band.height (k:=3251738) (na4K 9) (na4L 9)) (Band.height (k:=3435738) (na4M 9) (Band.height (k:=3522738) (na4N 9) (na4O 9)))))))
theorem nl7E:ResidualFrom 3 21 9 85045 3619949:=
 RidgePass19.Item.discharge (dep:=4) (conclude (b:=21) (u:=9) (j:=3619949) (q:=85045) (dep:=4) (by decide) (by decide) (by decide) no4o) (by decide)
end Aster71.Contact.GablePass19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 38000
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na5g(gg:ℕ):Band 4 22 9 85841000000000000 3197917 3257916 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1516245,691680,3999999,1479546,17793,2,⟨257555777178369302299678,52329827374400109,14947514264804641115311⟩⟩,⟨286121697825864530968949822,1175417370,(Aster71.Swell.mesh18 721753 16 1 262351164 12823665 [8055288,6532219,5038668,3786710,2820031,2110471,1594187,1220148,950120,747530,599585,483848,398540,329467,274759,234095,197485,171547,146341,129380])⟩⟩ Kq
theorem na5h(gg:ℕ):Band 4 22 9 85841000000000000 3257917 3322916 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1527031,706842,3999999,1495549,17869,2,⟨276024890384472783718242,279795581225385555,15974271402991590167999⟩⟩,⟨310383820689987937542288527,1200505027,(Aster71.Swell.mesh18 311842 5 1 268477705 24088056 [13135570,9291967,6264985,4196933,2860427,2000642,1435643,1060420,798913,616944,485872,386275,315110,256885])⟩⟩ Kq
theorem na5i(gg:ℕ):Band 4 22 9 85841000000000000 3322917 3391916 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1521970,713375,3999999,1483460,17984,1,⟨274777202436643667880508,159423794666925381,8152132185729462731072⟩⟩,⟨324494926962909883375196155,1211276293,(Aster71.Swell.mesh18 535031 6 1 277721651 46836841 [20166554,11583242,6614050,3949194,2489643,1653455,1144983,822875,609797])⟩⟩ Kq
theorem na5k(gg:ℕ):Band 4 22 9 85841000000000000 3391917 3462916 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1531041,732635,3999999,1464911,15670,2,⟨283241983884288437382983,1038593562469816630015,15352300208281194612320⟩⟩,⟨365717633606048890418161092,1243134680,(Aster71.Swell.mesh18 137369 1 1 302326163 97084295 [27406113,11888355,5755217,3132692,1871524])⟩⟩ Kq
theorem na5l(gg:ℕ):Band 4 22 9 85841000000000000 3462917 3532916 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1639384,795815,3999999,1328595,5136,4,⟨235799725973128679972880,8583233865423559798911,12814263813798143818509⟩⟩,⟨494834751132662660352529637,1347967466,(Aster71.Swell.mesh18 596861 4 1 317905420 108214277 [28956734,12215933,5834311,3155579,1878510])⟩⟩ Kq
theorem na5m(gg:ℕ):Band 4 22 9 85841000000000000 3532917 3610916 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1600856,795090,3999999,1290583,4648,4,⟨218237338267762937713490,8537246102515002425331,11323936200760187404667⟩⟩,⟨519229541930202043463821762,1346630005,(Aster71.Swell.mesh18 238527 1 1 377046716 214641220 [29270921,9549027])⟩⟩ Kq
theorem na5n(gg:ℕ):Band 4 22 9 85841000000000000 3610917 3685415 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1580676,805619,3999999,1271148,4385,4,⟨216614935684234020310870,8721196474774823978239,11050034625900288948077⟩⟩,⟨611043502993955039764444962,1363966190,[(402809,520423205),(805618,930856995)]⟩⟩ Kq
theorem na5p(gg:ℕ):Band 4 22 9 85841000000000000 2903890 3052916 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=120892) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1449312,634996,3999999,1414438,17170,3,⟨196974188670114989982173,0,17170639175233808854807⟩⟩,⟨230481213650463897344978084,1081542471,(Aster71.Swell.mesh18 476247 4 1 279285194 79896603 [24848160,11382250,5662011,3126553,1881580])⟩⟩ Kq
theorem na5q(gg:ℕ):Band 4 22 9 85841000000000000 3052917 3142916 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=120892) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1521978,682222,3999999,1508180,17850,4,⟨261937698729059961523853,0,29408329440237527167179⟩⟩,⟨296463413780777106076622437,1159822188,(Aster71.Swell.mesh18 639583 5 1 291064928 88007069 [26163899,11679588,5734179,3142429,1886376])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na5r(gg:ℕ):Band 4 22 9 85841000000000000 3142917 3220916 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=120892) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1507851,688728,3999999,1491655,17942,3,⟨259255775348569834389087,0,22407031851392954429723⟩⟩,⟨301925832576884776290447750,1170507076,(Aster71.Swell.mesh18 258273 2 1 292255858 89236283 [26313231,11692081,5725903,3136829,1878414])⟩⟩ Kq
theorem na5s(gg:ℕ):Band 4 22 9 85841000000000000 3220917 3297916 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=120892) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1536440,708689,3999999,1518426,17923,3,⟨287612029637351005697500,0,24412299647499654991957⟩⟩,⟨333584118838705603205963470,1203593679,(Aster71.Swell.mesh18 132879 1 1 297151414 92715460 [26839399,11803117,5752469,3141751,1880409])⟩⟩ Kq
theorem na5t(gg:ℕ):Band 4 22 9 85841000000000000 3297917 3383916 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=120892) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1534330,722544,3999999,1530888,18165,3,⟨303185539917602978679925,0,25861406151072003303848⟩⟩,⟨352163357775105348380073723,1226474660,(Aster71.Swell.mesh18 135477 1 1 300163728 95235673 [27171207,11854357,5754867,3136895,1875474])⟩⟩ Kq
theorem na5u(gg:ℕ):Band 4 22 9 85841000000000000 3383917 3473916 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=120892) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1534747,738390,3999999,1534898,17924,3,⟨321703142124831794591117,0,27032945733167338622525⟩⟩,⟨374884927744103754329425364,1252659793,(Aster71.Swell.mesh18 138448 1 1 303652312 98116940 [27544927,11913233,5758996,3132513,1870688])⟩⟩ Kq
theorem na5v(gg:ℕ):Band 4 22 9 85841000000000000 3473917 3567916 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=120892) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1508879,746833,3999999,1525912,17949,3,⟨324251846011971933888590,0,27433310098543601302214⟩⟩,⟨409490801283715176341950007,1266512811,(Aster71.Swell.mesh18 896199 4 1 360158838 199364879 [28621984,9468368])⟩⟩ Kq
theorem na5w(gg:ℕ):Band 4 22 9 85841000000000000 3567917 3654916 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=120892) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1535915,783433,3999999,1557083,18056,3,⟨375690510880417500971079,0,31377856143769661927593⟩⟩,⟨478485400200680212883333751,1327119330,(Aster71.Swell.mesh18 940119 4 1 372396969 211159781 [29012089,9482724])⟩⟩ Kq
theorem na5x(gg:ℕ):Band 4 22 9 85841000000000000 3654917 3685415 gg 3600 14750:=by
 refine nab6 (δ:=0) (ε:=120892) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1522211,802487,3999999,1553057,18180,3,⟨390828676387963327457155,0,32961818981963470860314⟩⟩,⟨583336733716311933498358558,1358577462,[(401243,518172425),(802486,927111790)]⟩⟩ Kq
theorem nu2J  : Band 4 22 9 85841000000000000 2903890 2952916 0 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1489080,657161,3788169,1165883,4159,0,225241,0,⟨119967425332930175036189,4772663702944710473803,0⟩⟩,⟨241848080131128553425451226,1116875459,(Aster71.Swell.mesh18 231939 4 1 257647903 18849964 [14106685,9921542,5873498,3958670,2707526,1898019,1365321,1010036,762753,588755,461893,371125,300166,246648])⟩⟩ Kq
theorem nu2L  : Band 4 22 9 85841000000000000 2952917 3006916 0 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1540683,686580,3766666,1202257,4054,0,237494,0,⟨137943030945459302408095,5718168314314622993511,0⟩⟩,⟨288767321523287226513009240,1165526458,(Aster71.Swell.mesh18 171645 2 1 271141603 40299589 [24283536,11200931,6326823,3773953,2376548,1577612,1091012,785741,580340])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu2M  : Band 4 22 9 85841000000000000 3006917 3044916 0 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1572389,708375,3616626,1229653,4226,0,245746,0,⟨154402878001827549888201,6290228187104485312482,0⟩⟩,⟨331281483965408676160011856,1200645962,(Aster71.Swell.mesh18 531281 4 1 286969042 94891956 [26562764,11106328,5331017,2890657,1723203])⟩⟩ Kq
theorem nu2K  : Band 4 22 9 85841000000000000 3044917 3082916 0 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1445095,657595,3869904,1140782,4466,0,229107,0,⟨115545321795715503060479,4412895910434360677507,0⟩⟩,⟨249912208654654630042197451,1117957522,(Aster71.Swell.mesh18 123299 1 1 280635335 84767568 [25278049,11258989,5528196,3030593,1817625])⟩⟩ Kq
theorem nu3n  : Band 4 22 9 85841000000000000 2903890 2952916 0 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1719924,766572,3999999,1547223,14238,3,248862,0,⟨328167304690737989665455,3524525040973581941094,24182662763816310594363⟩⟩,⟨434664178115856929259368060,1299934670,(Aster71.Swell.mesh18 676387 10 1 281326743 27035118 [14440898,10018604,6639285,4390885,2963361,2059779,1472344,1082121,814058,628534,492398,391893,319392,261294])⟩⟩ Kq
theorem nu3p  : Band 4 22 9 85841000000000000 2952917 3006916 0 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1656661,741814,3999999,1442230,11162,3,241624,0,⟨260419780944912987772813,4376702732018060555904,17109229536978486848955⟩⟩,⟨390307181970990252201413083,1258790687,(Aster71.Swell.mesh18 370907 4 1 285138951 49279927 [20961078,11924848,6763847,4024145,2531215,1676753,1159590,834616,617411])⟩⟩ Kq
theorem nu3q  : Band 4 22 9 85841000000000000 3006917 3044916 0 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1575384,711116,3999999,1260740,5309,2,242679,0,⟨167535469125501347777622,5970777677396729589782,4692629347382870277323⟩⟩,⟨341799604836642617812355674,1207760699,(Aster71.Swell.mesh18 533337 4 1 298350021 92989818 [26941915,11855365,5778071,3156735,1889546])⟩⟩ Kq
theorem nu3o  : Band 4 22 9 85841000000000000 3044917 3082916 0 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1474495,669982,3999999,1179923,4670,3,228204,0,⟨130508980052980914977694,4745243816141667343055,5223201557543653473860⟩⟩,⟨270547977161167601458631293,1139409124,(Aster71.Swell.mesh18 628108 5 1 287521899 86013126 [25802118,11575144,5697115,3126035,1877832])⟩⟩ Kq
theorem nu31  : Band 4 22 9 85841000000000000 2903890 2952916 0 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1610085,714144,3999999,1520265,17007,3,222007,0,⟨282608837322793834566100,996381636035101263603,23554771422975042838551⟩⟩,⟨341186447896125110606854314,1212901766,(Aster71.Swell.mesh18 89268 1 1 279471866 46669001 [20187835,11639409,6663935,3985711,2516384,1670636,1158134,832596,617146])⟩⟩ Kq
theorem nu34  : Band 4 22 9 85841000000000000 2952917 3006916 0 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1660851,747008,3999999,1565939,17169,3,239595,0,⟨326260077541213844780726,1458497522592176778590,26912837970608949678260⟩⟩,⟨399236904848549936678100455,1267387547,(Aster71.Swell.mesh18 93376 1 1 286114785 49786301 [21104545,11974498,6780649,4028111,2532566,1676918,1160436,833234,617084])⟩⟩ Kq
theorem nu35  : Band 4 22 9 85841000000000000 3006917 3044916 0 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1570704,715478,3999999,1517320,18772,2,235094,0,⟨284531345046243945051671,29723243507424075394,16993014230674274301470⟩⟩,⟨334501875353718235263435024,1214946872,(Aster71.Swell.mesh18 357739 4 1 278985637 46908828 [20225656,11630496,6645506,3971591,2505059,1662334,1150948,829068,613655])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu32  : Band 4 22 9 85841000000000000 3044917 3082916 0 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1530594,706743,3999999,1482128,18275,2,231779,0,⟨265894346539112721117093,7479192349484371170,15876415993694288835817⟩⟩,⟨315093339810315691476901735,1200355434,(Aster71.Swell.mesh18 530057 6 1 276710414 46160711 [19980153,11524532,6599806,3947859,2491606,1655948,1147265,824786,611363])⟩⟩ Kq
theorem nu33  : Band 4 22 9 85841000000000000 3082917 3146916 0 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1604961,736166,3999999,1366764,9395,2,244198,0,⟨226208873352707902420501,4736576411257771528238,9272182750964000367752⟩⟩,⟨384451562206945654700298089,1249258767,(Aster71.Swell.mesh18 138031 1 1 304338749 97414127 [27575093,11980451,5804471,3160835,1888790])⟩⟩ Kq
theorem nu2N  : Band 4 22 9 85841000000000000 2903890 2952916 1 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1496644,658654,3917945,1174303,4325,0,228089,1,⟨122823256061256459632541,4780512120499303256876,0⟩⟩,⟨243282469252955353160461253,1120248456,(Aster71.Swell.mesh18 558424 13 1 258669521 9988030 [7670547,7668469,5226999,3634961,2722557,2046673,1551401,1190624,929138,733234,587113,475068,391681,324012,270358,230487,195563,166903,146362,126494])⟩⟩ Kq
theorem nu2P  : Band 4 22 9 85841000000000000 2952917 3006916 1 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1545692,684611,3999999,1210573,4334,0,235293,1,⟨140250812474787252307303,5589338829752346094347,0⟩⟩,⟨290898598733964770331504974,1163866080,(Aster71.Swell.mesh18 256729 3 1 276688691 40344524 [22965394,11313830,6541916,3937787,2493951,1660421,1153973,828718,615542])⟩⟩ Kq
theorem nu2Q  : Band 4 22 9 85841000000000000 3006917 3044916 1 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1542897,691663,3999999,1211609,4459,0,239212,1,⟨144239770908708426628910,5619924957174782221124,0⟩⟩,⟨298809835474915448349873378,1175499406,(Aster71.Swell.mesh18 518747 6 1 276859870 42064415 [22140124,11383671,6561985,3941333,2493820,1660122,1151414,828395,614368])⟩⟩ Kq
theorem nu2O  : Band 4 22 9 85841000000000000 3044917 3082916 1 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1438712,651700,3974735,1140003,4689,0,226186,1,⟨114216106798624089180759,4197117305324824442448,0⟩⟩,⟨244018786705672904919183690,1108898929,(Aster71.Swell.mesh18 488775 4 1 282110833 83075473 [25244977,11408715,5635677,3100880,1862405])⟩⟩ Kq
theorem nu3r  : Band 4 22 9 85841000000000000 2903890 2952916 1 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1441697,636271,3999999,1230700,8214,4,210910,1,⟨138339541411545307816963,2854801795196924929984,10786161711468346907067⟩⟩,⟨216397790247642502209058338,1083611888,(Aster71.Swell.mesh18 112283 2 1 255482926 20507779 [11534641,8407527,5823061,3987834,2758547,1951608,1411676,1048807,793584,615882,483317,388806,313794,260031])⟩⟩ Kq
theorem nu3t  : Band 4 22 9 85841000000000000 2952917 3006916 1 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1536726,687718,3999999,1314431,9190,3,232637,1,⟨183356641439808532041025,3692725646252140897771,11220970004723603473448⟩⟩,⟨286660620807681020236943765,1168959599,(Aster71.Swell.mesh18 60681 1 1 265636508 23048086 [12688806,9059353,6157812,4153127,2843211,1994173,1436087,1060805,802034,619156,486902,389235,315721,259435])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu2T  : Band 4 22 9 85841000000000000 2952917 3006916 2 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1507867,666543,3967192,1186841,4572,0,233921,2,⟨128823196058135188423766,4907652875520704957960,0⟩⟩,⟨257376710926655607578594366,1133652673,(Aster71.Swell.mesh18 705751 12 1 262741014 20167646 [13947000,8970892,6011192,4074975,2798836,1966903,1420654,1049008,795677,613907,481981,387376,312393,258726])⟩⟩ Kq
theorem nu2U  : Band 4 22 9 85841000000000000 3006917 3044916 2 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1574146,703731,3965007,1235692,4523,0,250541,2,⟨155480950664787273889064,6051698068742793692912,0⟩⟩,⟨319517389124750113844536144,1195322594,(Aster71.Swell.mesh18 263899 3 1 278085919 43720886 [22084794,11484811,6581940,3939945,2486733,1651974,1146430,822448,610453])⟩⟩ Kq
theorem nu2S  : Band 4 22 9 85841000000000000 3044917 3082916 2 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1576072,710316,3919302,1237669,4500,0,246880,2,⟨158309900140275946160885,6240387296432820924475,0⟩⟩,⟨340211852668821305763421997,1205900354,(Aster71.Swell.mesh18 532737 4 1 296215328 93068682 [27126524,11702890,5686317,3101884,1855172])⟩⟩ Kq
theorem nu3v  : Band 4 22 9 85841000000000000 2903890 2952916 2 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1532449,675361,3999999,1374419,12433,3,221690,2,⟨201450941527786498247585,2218824348704751649315,14628977626490973340895⟩⟩,⟨268527447248577915459139348,1148537343,(Aster71.Swell.mesh18 176181 4 1 260209021 12315447 [7783665,6348029,4926964,3723228,2787604,2093764,1585433,1218000,948475,750120,598709,486257,398929,331900,276069,234233,199641,172538,147236,129109])⟩⟩ Kq
theorem nu3x  : Band 4 22 9 85841000000000000 2952917 3006916 2 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1651215,735161,3999999,1428601,10683,3,244962,2,⟨250432575508924599595912,4446089456037890883430,16039891212741477397828⟩⟩,⟨371617958270110723833287481,1247778675,(Aster71.Swell.mesh18 583804 9 1 275240058 25418336 [13741719,9643206,6453697,4301079,2919378,2035239,1460386,1073627,810621,624698,490607,391786,317530,260747])⟩⟩ Kq
theorem nu3y  : Band 4 22 9 85841000000000000 3006917 3044916 2 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1702766,763567,3999999,1383809,6499,3,260435,2,⟨237834809597029357036946,7599570176633768648983,10828472109140182619321⟩⟩,⟨435448501060242195592634643,1294904697,(Aster71.Swell.mesh18 572675 6 1 289717309 51328395 [21561252,12147110,6845446,4054749,2543737,1684130,1163848,835256,618350])⟩⟩ Kq
theorem nu3w  : Band 4 22 9 85841000000000000 3044917 3082916 2 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1649816,744702,3999999,1319702,4965,4,252845,2,⟨201650881079883630021908,7473465398461413016102,10232105824098983459251⟩⟩,⟨393504755078349911293146521,1263535305,(Aster71.Swell.mesh18 372351 4 1 286055359 49049065 [21578367,11947302,6767722,4023210,2529373,1675001,1158134,833448,616483])⟩⟩ Kq
theorem nu4b  : Band 4 22 9 85841000000000000 2903890 2952916 2 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1535995,686493,3792926,1492389,18329,3,226002,2,⟨254080532445525084740403,32640602143714567415,22439682412502433995965⟩⟩,⟨282453383567914400043617708,1165540396,(Aster71.Swell.mesh18 484583 8 1 258788778 23573601 [12796671,9014710,6053842,4045178,2750826,1920267,1377189,1016593,766472,590909,464213,370804,300587,246879])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu3e  : Band 4 22 9 85841000000000000 3006917 3044916 7 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1507501,667878,3634530,1178882,4026,0,284987,7,⟨127626600469900518946217,5063328774616229476220,0⟩⟩,⟨252146127870634641461930827,1133613770,(Aster71.Swell.mesh18 174229 4 1 252760997 10208356 [7836870,8033855,5772617,3607213,2665791,1981678,1488390,1136387,880655,693940,552074,447389,366346,304418,252723,214285,182487,157700,134321,117813])⟩⟩ Kq
theorem nu3c  : Band 4 22 9 85841000000000000 3044917 3082916 7 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1516930,671964,3670128,1184378,3941,0,280282,7,⟨130072146181339144744589,5234281372370608716274,0⟩⟩,⟨262240794136779741035545179,1140639986,(Aster71.Swell.mesh18 948655 16 1 259105675 18854159 [14275283,11410331,5913286,3941150,2676835,1867028,1339203,986415,744224,573627,450562,359852,291684,239551])⟩⟩ Kq
theorem nu3P  : Band 4 22 9 85841000000000000 2903890 2952916 7 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1505926,664052,3999999,1346840,12058,3,317461,7,⟨187282277064320546509846,2090910216139796873743,13469532056028940843304⟩⟩,⟨251920120282974377208694037,1129753554,(Aster71.Swell.mesh18 822847 19 1 257967413 12003648 [7610917,6224382,4848782,3674390,2758060,2073979,1576164,1211040,943977,745109,598696,484858,397939,329077,277640,233841,199346,170167,149197,128971])⟩⟩ Kq
theorem nu3R  : Band 4 22 9 85841000000000000 2952917 3006916 7 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1427866,630558,3776036,1238901,9414,3,280563,7,⟨139697337985119599686819,2340305051321194861986,9003830838673992158965⟩⟩,⟨204484914219428520988304209,1072611313,(Aster71.Swell.mesh18 123370 3 1 244208931 11435121 [7242416,5916321,4602596,3485186,2612197,1964263,1491356,1144334,892394,706181,563762,458071,376958,310790,261241,221920,187210,161723,140975,120735])⟩⟩ Kq
theorem nu3S  : Band 4 22 9 85841000000000000 3006917 3044916 7 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1603789,712029,3999999,1282820,4853,4,313884,7,⟨175840165100010320015516,6337420254077787461010,8881486485008877576330⟩⟩,⟨326558687923930614834562153,1209382775,(Aster71.Swell.mesh18 928733 20 1 268907955 12061052 [9121086,7275624,5180565,3875131,2878767,2146416,1617572,1238693,960853,755998,605886,489685,400186,333462,278198,233915,201224,171826,147475,130353])⟩⟩ Kq
theorem nu3Q  : Band 4 22 9 85841000000000000 3044917 3082916 7 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1496399,663406,3999999,1210930,5398,3,267335,7,⟨138661954423990311475758,4437392077979224470832,6036380708283299943428⟩⟩,⟨253470181852291904095103821,1128645882,(Aster71.Swell.mesh18 643894 11 1 260966502 21829560 [12141809,8754158,6004015,4076980,2806906,1975285,1426206,1055512,799157,616537,487120,388821,315546,259399])⟩⟩ Kq
theorem nu4A  : Band 4 22 9 85841000000000000 2903890 2952916 7 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1529082,676669,3999999,1464648,16390,4,317379,7,⟨238105268519573007333498,659864224646525841561,26002814872887914865196⟩⟩,⟨273206971458159196279848149,1150682633,(Aster71.Swell.mesh18 59706 1 1 263729573 22474606 [12435840,8921809,6091213,4122415,2829284,1987962,1433450,1059849,801867,619349,487253,389636,316127,259821])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu3g  : Band 4 22 9 85841000000000000 3044917 3082916 8 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1542699,686051,3999999,1214380,4571,0,329414,8,⟨144324182998299939103489,5408988346045339714929,0⟩⟩,⟨293482652716668438406945879,1166231313,(Aster71.Swell.mesh18 257269 3 1 274942122 42438533 [21060751,11326723,6544736,3937727,2493217,1659633,1153289,828155,615087])⟩⟩ Kq
theorem nu3T  : Band 4 22 9 85841000000000000 2903890 2952916 8 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1514328,667951,3999999,1363759,12655,3,333963,8,⟨195408669640489186007878,1927766859089383859304,14391407643985063464865⟩⟩,⟨266951445400428446649573736,1136226113,(Aster71.Swell.mesh18 500963 6 1 269518624 42433480 [18872958,11128276,6472710,3909772,2482595,1656402,1150575,828664,615027])⟩⟩ Kq
theorem nu3V  : Band 4 22 9 85841000000000000 2952917 3006916 8 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1469739,653913,3999999,1285761,10214,3,326944,8,⟨162712248694815733159324,2494676506198467824842,10816857616134358734297⟩⟩,⟨239193269448748083593007617,1112857457,(Aster71.Swell.mesh18 346189 6 1 258909920 21376438 [11932520,8633041,5939852,4045389,2787229,1965242,1420294,1051861,796800,617062,483924,388026,314961,258955])⟩⟩ Kq
theorem nu3W  : Band 4 22 9 85841000000000000 3006917 3044916 8 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1582195,706437,3999999,1277365,5361,4,353206,8,⟨173613544019748143628514,5823537794114203283784,9528482599491123425122⟩⟩,⟨319605358611528067156160708,1200059792,(Aster71.Swell.mesh18 872657 14 1 269463511 23974988 [13103680,9292505,6276758,4212090,2875117,2010974,1444618,1067513,805587,620396,489496,390301,315403,261058])⟩⟩ Kq
theorem nu3U  : Band 4 22 9 85841000000000000 3044917 3082916 8 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1417317,633635,3999999,1143054,4699,4,316805,8,⟨111800196937956388265771,3787766319551847136045,6036130203255842779317⟩⟩,⟨211313563306830062109966756,1079150986,(Aster71.Swell.mesh18 894543 16 1 255360400 19611942 [12283130,8372530,5801637,3972623,2749946,1944120,1408042,1044418,792081,612898,482848,386535,313883,258155])⟩⟩ Kq
theorem nu4F  : Band 4 22 9 85841000000000000 2903890 2952916 8 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1487457,658294,3999999,1419927,16495,3,329135,8,⟨211531669177083902701435,381852315550758531230,17975121824003099015965⟩⟩,⟨251761524811069293073016525,1120167761,(Aster71.Swell.mesh18 329147 4 1 267278302 41578872 [18594931,11013865,6425854,3890901,2474209,1650455,1146709,828007,613928])⟩⟩ Kq
theorem nu4I  : Band 4 22 9 85841000000000000 2952917 3006916 8 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1501726,670881,3999999,1434048,16427,3,335428,8,⟨224255407648573233410677,489792843605755512095,18842573434752836700312⟩⟩,⟨268125253235243652039626860,1141009569,(Aster71.Swell.mesh18 83860 1 1 269803469 42750091 [18958348,11151919,6475336,3907090,2480222,1652381,1148139,826738,613508])⟩⟩ Kq
theorem nu4J  : Band 4 22 9 85841000000000000 3006917 3044916 8 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1483822,666950,3999999,1433401,16871,3,333463,8,⟨222123968021871387313605,263122128133207650033,18970389371389161364457⟩⟩,⟨255275465973782851837150536,1134442812,(Aster71.Swell.mesh18 117697 2 1 261289837 22036114 [12228568,8798754,6021373,4084677,2805916,1975186,1423590,1054869,796611,617316,483884,388918,313659,259772])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 38000
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na4P(gg:ℕ):Band 4 22 9 85841000000000000 3082917 3146916 gg 0 1820:=by
 refine nab6 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1547560,680081,3999999,1214114,4265,0,⟨141065359340128025363884,5488721996526535478815,0⟩⟩,⟨276278937035456111363208146,1156394298,(Aster71.Swell.naa6 29 32907 266417419 5200528 32907 0 2 8660378 0x4e6164f9b9671781ebe70d715850616fd9ff14727700ef3b995d9767ca38c6225c0878304e63efc8f0c8405a0b20a89f356421871b70de79c4d70db5ed261634713f55fd12bd851aca7f415831c8551d7033b8)⟩⟩ Kq
theorem na4Q(gg:ℕ):Band 4 22 9 85841000000000000 3146917 3197916 gg 0 1820:=by
 refine nab6 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1533659,683132,3999999,1204496,4231,0,⟨139334184658100565713923,5502953720743426367193,0⟩⟩,⟨289444127377772265648616170,1161373955,(Aster71.Swell.mesh18 170783 2 1 277240165 39273677 [23804329,11372778,6530043,3931601,2490211,1659054,1150230,829671,613621])⟩⟩ Kq
theorem na4R(gg:ℕ):Band 4 22 9 85841000000000000 3197917 3257916 gg 0 1820:=by
 refine nab6 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1537630,693211,3922571,1208506,4213,0,⟨144877837269560701371205,5702921177207406369416,0⟩⟩,⟨312517401896462599241185047,1177514311,(Aster71.Swell.mesh18 129977 1 1 293204325 88809071 [27973862,11600802,5661234,3093984,1852513])⟩⟩ Kq
theorem na4S(gg:ℕ):Band 4 22 9 85841000000000000 3257917 3391916 gg 0 1820:=by
 refine nab6 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1632731,748478,3999999,1279699,4115,0,⟨186709259087183961558215,7806959182889015966319,0⟩⟩,⟨414207293458619925079517940,1269708127,(Aster71.Swell.mesh18 701698 5 1 311809666 95223603 [32213838,12054843,5824902,3166792,1892709])⟩⟩ Kq
theorem na4T(gg:ℕ):Band 4 22 9 85841000000000000 3391917 3462916 gg 0 1820:=by
 refine nab6 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1531205,726550,3999999,1211482,4358,0,⟨158960050345150464662110,6334116490618803194282,0⟩⟩,⟨383314546978834433082686247,1233081184,(Aster71.Swell.mesh18 217965 1 1 353905991 192648864 [28485214,9502796])⟩⟩ Kq
theorem na4U(gg:ℕ):Band 4 22 9 85841000000000000 3462917 3532916 gg 0 1820:=by
 refine nab6 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1616120,783932,3999999,1279435,4548,0,⟨204481985076146152539748,8389923555448130097551,0⟩⟩,⟨575488793701390497412888769,1328239346,[(391966,509070217),(783932,907259541)]⟩⟩ Kq
theorem na4V(gg:ℕ):Band 4 22 9 85841000000000000 3532917 3610916 gg 0 1820:=by
 refine nab6 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1550381,770183,3720101,1224993,4153,0,⟨180193786160700907841357,7611412793069417160040,0⟩⟩,⟨521025705175244333039901660,1303427479,[(385091,496063441),(770182,889109858)]⟩⟩ Kq
theorem na4W(gg:ℕ):Band 4 22 9 85841000000000000 3610917 3685415 gg 0 1820:=by
 refine nab6 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1558018,796903,3792712,1240925,4563,0,⟨198233692930266265429729,8169520368786989007005,0⟩⟩,⟨580219820340922910292135915,1348118062,[(398451,511846314),(796902,919174758)]⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na4X(gg:ℕ):Band 4 22 9 85841000000000000 3082917 3146916 gg 1820 2100:=by
 refine nab6 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1497126,659123,3999999,1193495,4668,2,⟨130861115639801369496773,4634705377321925220395,3453662258856887529243⟩⟩,⟨241440251737439394817830298,1121577863,(Aster71.Swell.naa6 58 16478 256290766 1268245 16478 0 2 2412192 0xb108bf713e477bb2217a764c57e5cc336cf5c5fb99f548ef3095601137e6baa5b968a0470e94021e660e20d1c5334660ede4bf239268890c8baf2cd92b856f30af2814dab4c7c1d04881823b4d8198dd31bc6af1ab3b573c6230f4cd794e115aa9244c34ab48d1f5e4db039b4b5c84fb9229917df8f13aa36d023b50916c8a88682a25fa127bd0673251192474d07661e1975dbb2dfdf5e1c0)⟩⟩ Kq
theorem na4Y(gg:ℕ):Band 4 22 9 85841000000000000 3146917 3197916 gg 1820 2100:=by
 refine nab6 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1546164,690773,3999999,1234952,4642,3,⟨153265194477065603789496,5576713029757250438892,5885610906054724781164⟩⟩,⟨294459509302200188145771967,1174043248,(Aster71.Swell.mesh18 121901 2 1 268567228 21134116 [14613453,9301448,6177135,4164484,2847935,1998352,1437007,1063037,801797,620751,486237,390585,314867,260677])⟩⟩ Kq
theorem na4Z(gg:ℕ):Band 4 22 9 85841000000000000 3197917 3257916 gg 1820 2100:=by
 refine nab6 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1577708,711872,3999999,1247841,4505,1,⟨163733779286399394497584,6287506228171411544834,2049074508894945112767⟩⟩,⟨334137790619336244979043015,1209018773,(Aster71.Swell.mesh18 88984 1 1 281152967 43862281 [22796413,11599806,6640006,3970890,2506811,1664185,1153613,829320,614707])⟩⟩ Kq
theorem na40(gg:ℕ):Band 4 22 9 85841000000000000 3257917 3391916 gg 1820 2100:=by
 refine nab6 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1601170,734074,3999999,1261360,4154,1,⟨175892757772068718069647,7164019962161617073558,2079750515330700711376⟩⟩,⟨384411160887142591982329836,1245787717,(Aster71.Swell.mesh18 963472 7 1 307295287 93571094 [30999658,11968853,5801580,3159996,1888532])⟩⟩ Kq
theorem na41(gg:ℕ):Band 4 22 9 85841000000000000 3391917 3462916 gg 1820 2100:=by
 refine nab6 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1513897,719928,3999999,1201519,3745,4,⟨153135842650994388335636,6403651187494704639963,6927128161936230845195⟩⟩,⟨369514368260409389179380785,1222071022,(Aster71.Swell.mesh18 647935 3 1 352364751 189735552 [29226931,9484267])⟩⟩ Kq
theorem na42(gg:ℕ):Band 4 22 9 85841000000000000 3462917 3532916 gg 1820 2100:=by
 refine nab6 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1780796,865981,3999999,1402524,3883,4,⟨297483682357838783178418,13324229629839302330114,12446322017785000638932⟩⟩,⟨735954516865688187466140612,1464475171,(Aster71.Swell.mesh18 259794 1 1 403367403 235894075 [31327644,9699067])⟩⟩ Kq
theorem na43(gg:ℕ):Band 4 22 9 85841000000000000 3532917 3610916 gg 1820 2100:=by
 refine nab6 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1822844,907487,3999999,1435380,3893,4,⟨338454634438430105587578,15655456445507247195201,14050927829224064278786⟩⟩,⟨991606419382452243456708599,1533262204,[(453743,577630063),(907486,1043872932)]⟩⟩ Kq
theorem na44(gg:ℕ):Band 4 22 9 85841000000000000 3610917 3685415 gg 1820 2100:=by
 refine nab6 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1599884,819003,3347923,1255795,3198,4,⟨209215095510027807235889,10051896069297897462823,8424587076131596226539⟩⟩,⟨635487377406820348944009254,1381905459,[(409501,516236988),(819002,939344174)]⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na45(gg:ℕ):Band 4 22 9 85841000000000000 3146917 3197916 gg 2100 2530:=by
 refine nab6 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1559911,698797,3999999,1314361,7918,3,⟨188650673907137787965314,4448860306048371380898,10390924361846819057523⟩⟩,⟨297448186134455569361508216,1187351094,(Aster71.Swell.naa6 42 23822 261314921 3347122 23822 0 2 5117952 0x34fccbd9bcd81d1c649db683c1c4402d8aa41139849594545e03de26bdd5aad020d132361e08a9d98d84403c996a4b9d862b06906070df594ce5ac41175de303809c279c8c954ba2e6a89868030f608cf68dd5fbf318312fe0f76d823e509498e9b0d259f6dbffd4557b07bb45ec6827b36e3d001)⟩⟩ Kq
theorem na46(gg:ℕ):Band 4 22 9 85841000000000000 3197917 3257916 gg 2100 2530:=by
 refine nab6 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1482854,669984,3999999,1193969,4829,3,⟨135400841379695540372249,4738488906505875176187,5533203475152300618547⟩⟩,⟨259289605847127444028904371,1139448238,(Aster71.Swell.mesh18 768511 13 1 262520764 21434718 [13061984,8836017,6040862,4090770,2810002,1975352,1425856,1052732,797380,615966,485703,386521,314477,258477])⟩⟩ Kq
theorem na47(gg:ℕ):Band 4 22 9 85841000000000000 3257917 3391916 gg 2100 2530:=by
 refine nab6 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1567448,718929,3999999,1244983,4357,2,⟨166392673862210221619360,6453369349759636739885,4103693084903300597096⟩⟩,⟨341704435749462652447743659,1220633943,(Aster71.Swell.mesh18 89866 1 1 283741369 43051053 [24527160,11663382,6654371,3971752,2504341,1661261,1150995,827144,612937])⟩⟩ Kq
theorem na48(gg:ℕ):Band 4 22 9 85841000000000000 3391917 3462916 gg 2100 2530:=by
 refine nab6 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1577092,749619,3999999,1256700,4115,4,⟨182773003970249818387632,7423893554641036252503,8599657515173275519935⟩⟩,⟨431520354396503710639991033,1271379415,(Aster71.Swell.mesh18 449771 2 1 362012869 199923135 [28818095,9546383])⟩⟩ Kq
theorem na49(gg:ℕ):Band 4 22 9 85841000000000000 3462917 3532916 gg 2100 2530:=by
 refine nab6 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1582709,765913,3354539,1255077,3808,4,⟨188811441268109568541773,8015024448747154411706,8487066185525671458774⟩⟩,⟨448386522285527071278795810,1294061732,(Aster71.Swell.mesh18 919095 4 1 351252098 211360328 [25826515,8197291])⟩⟩ Kq
theorem na5a(gg:ℕ):Band 4 22 9 85841000000000000 3532917 3610916 gg 2100 2530:=by
 refine nab6 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1470185,730934,3999999,1172714,3755,4,⟨149771595460130329292074,6322500555299673765489,7096346337897774245665⟩⟩,⟨428628828615740322770060709,1240085102,[(365467,479049908),(730934,848344822)]⟩⟩ Kq
theorem na5b(gg:ℕ):Band 4 22 9 85841000000000000 3610917 3685415 gg 2100 2530:=by
 refine nab6 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1440124,736005,3999999,1149322,3640,4,⟨145823136282728384378582,6217606449452763001656,6974247954874562971352⟩⟩,⟨429143572521045963559481242,1248348342,[(368002,481470818),(736004,853729602)]⟩⟩ Kq
theorem na5c(gg:ℕ):Band 4 22 9 85841000000000000 2903890 2952916 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1505596,653400,3999999,1473907,17675,4,⟨227715486172562519564779,405499927755039302,25897876602774045729825⟩⟩,⟨241937983420160258150025224,1112168559,(Aster71.Swell.naa6 21 42613 256333981 11688701 42613 0 1 7437723 0x2d28fde52b9cab74dff1155e86b6c03c9bd7397cabc4e65e775091fdef2bb07415b7ff8f03ff1ba774e382daa047a5807ed28537d865aa6370e1c5c)⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem na5j(gg:ℕ):Band 4 22 9 85841000000000000 2952917 3006916 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1509408,661591,3999999,1485982,17861,4,⟨237050707383045855848125,29833432775197623,27018232031678353793495⟩⟩,⟨248899402796197647911617042,1125705383,(Aster71.Swell.naa6 29 32012 255953738 6455547 32012 0 2 9022590 0xf29807c524575eee87ec498317b9151c4c6da179c8ff5c39e9b8edc837a951b8d1c0fc684a5fe6854635245956ea0685290ee59f7f688b15b950fcb8c54e493a94b45c278a5c65d684a72a75e6fca5285502ee)⟩⟩ Kq
theorem na5o(gg:ℕ):Band 4 22 9 85841000000000000 3006917 3044916 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1511110,666718,3999999,1492062,17909,4,⟨242903013254897675980436,3761237826196294,27626337028227492551485⟩⟩,⟨252675142058800304342615143,1134177217,(Aster71.Swell.naa6 42 22729 255744458 3097659 22729 0 1 2385850 0xb98c6420c109d16014c1fd5e0c494017de2e5d113bcaa1227315cea80458ffcc422657da49437940f6270032e0f82c5724a9ad577533a829b90cb38888e849d571c8560029a0e4a1244e4b7c46e77f126e13f390a2c453dbb10d06e2050620cb71ccfab5b4415bcd9493500aeebae)⟩⟩ Kq
theorem na5d(gg:ℕ):Band 4 22 9 85841000000000000 3044917 3082916 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1492374,660231,3999999,1452678,17335,3,⟨226778320835244211924445,10392213797682551,19451395645127498830021⟩⟩,⟨242868394641009191034653059,1123386311,(Aster71.Swell.naa6 42 22507 254424423 3050487 22507 0 2 4705460 0x1a1edb45a6c7be2b2e1680fc70b98ffe39032f5a1594cf44b46f52015070da3b630dcad3b275ca8fe4a388a35a3bee0cc4698395f82536940431da5e929773cab59738640ac9554e40b42a61d4ec7db3e82befee290060fea5b6d61a7513cfeb5bbda71b6b975a4476859459efc43a9cb43ce08d)⟩⟩ Kq
theorem na5e(gg:ℕ):Band 4 22 9 85841000000000000 3082917 3146916 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1506167,673695,3999999,1475594,17649,3,⟨243367825102307099757212,19863664652717562,20917852216451633309319⟩⟩,⟨258097841262599106999146355,1145674791,(Aster71.Swell.naa6 58 16842 256236550 1581454 16842 0 2 2674866 0xe8c6dac480e240f43f9e256f9ec24f2b52a5aa53b9395e0e3ab0934ef2e4bf85d4588df7ff4f378bbc5053251c08d37c9747fc6f427d8a74f0a3ed9738ab065230ea135f3926cd134ed44f351483028909d76e5a1422ae28f87de7d7fd7af1cdec710b174f5df7c5f700656898e00f2bcaa415de55e650d299e2e4ddc48d709f21a3d4719a0a7e287be6724f6e37dec457ca54f850b84779abba)⟩⟩ Kq
theorem na5f(gg:ℕ):Band 4 22 9 85841000000000000 3146917 3197916 gg 2530 3600:=by
 refine nab6 (δ:=0) (ε:=3471) ?_ (nab0 Kq)
 unfold standard
 exact RidgePass19.buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1528300,691965,3999999,1505778,18068,3,⟨266961211864603993678517,636818428455916794,23018989900264796150989⟩⟩,⟨288640291821264294990387725,1175937554,(Aster71.Swell.mesh18 361025 8 1 262629495 12820273 [8055541,6533084,5041666,3788589,2823392,2112744,1595142,1222673,950427,749598,599448,485611,398115,331032,275205,233410,198872,170757,147658,128516])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu3u  : Band 4 22 9 85841000000000000 3006917 3044916 1 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1619215,726818,3999999,1308129,5797,3,246847,1,⟨191073567003599444569300,6411149378360040028080,8314173081729277871675⟩⟩,⟨360247863760311313835921948,1233872004,(Aster71.Swell.mesh18 363409 4 1 281854768 47894343 [20543175,11765579,6703374,3998227,2519783,1672044,1156456,831700,616252])⟩⟩ Kq
theorem nu3s  : Band 4 22 9 85841000000000000 3044917 3082916 1 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1528941,692485,3999999,1225439,4714,4,233967,1,⟨150445959490142228141409,5520684310920475106593,7781550520742216421329⟩⟩,⟨308248574558952625190544226,1176798994,(Aster71.Swell.mesh18 908886 7 1 293457460 89816464 [26437207,11729513,5742425,3143400,1883748])⟩⟩ Kq
theorem nu36  : Band 4 22 9 85841000000000000 2903890 2952916 1 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1440494,639735,3999999,1363538,15389,3,204582,1,⟨182608172224189865070643,586528101973797111321,15306558397458964134355⟩⟩,⟨219731283218374221609804460,1089323958,(Aster71.Swell.mesh18 338683 6 1 256024473 20688033 [11615934,8451336,5845262,3997465,2762591,1952135,1413047,1047695,794327,615543,482974,387415,314562,258693])⟩⟩ Kq
theorem nu39  : Band 4 22 9 85841000000000000 2952917 3006916 1 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1559429,704077,3888282,1524524,18819,3,221727,1,⟨278593432038295344555578,10509565973989854221,24706509618458382672041⟩⟩,⟨309450906724720285518398419,1195319644,(Aster71.Swell.mesh18 310622 5 1 265060909 24209089 [13132087,9243209,6204422,4142252,2816348,1966488,1409411,1040184,783136,604494,475920,378220,308516,251425])⟩⟩ Kq
theorem nu4a  : Band 4 22 9 85841000000000000 3006917 3044916 1 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1629434,734822,3999999,1506443,15196,3,237754,1,⟨289387130050273729666846,2160172215626664586136,22632541757779330694218⟩⟩,⟨374297139638556302184406506,1247134047,(Aster71.Swell.mesh18 367411 4 1 283434723 48659867 [20766465,11845043,6730535,4008670,2523152,1672111,1156699,832696,616074])⟩⟩ Kq
theorem nu37  : Band 4 22 9 85841000000000000 3044917 3082916 1 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1551379,706590,3999999,1492194,18008,2,231720,1,⟨269748115810395156168473,162963396014344821417,15857269945888565652994⟩⟩,⟨319300770238533543606371699,1200187746,(Aster71.Swell.mesh18 353295 4 1 277066751 46088321 [19975647,11534523,6609656,3957211,2498727,1659295,1149378,828205,613155])⟩⟩ Kq
theorem nu38  : Band 4 22 9 85841000000000000 3082917 3146916 1 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1622839,743877,3999999,1452535,13047,2,245206,1,⟨271728158542115810599841,3162896454042905811966,13334808998597327818056⟩⟩,⟨385909167043407674316722233,1262067548,(Aster71.Swell.mesh18 650892 7 1 284891758 49579645 [21016038,11925046,6750968,4011847,2521675,1668606,1156438,828530,615453])⟩⟩ Kq
theorem nu2R  : Band 4 22 9 85841000000000000 2903890 2952916 2 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1471591,645511,3853297,1154389,4205,0,224783,2,⟨114136316210650884517616,4445640709233256157482,0⟩⟩,⟨223513460065235032356678377,1098006023,(Aster71.Swell.naa6 29 31234 253208407 5068421 31234 0 2 8417366 0x2170a0e0653acc244e02933924b684c4670f675eb1b95e5f4b5c23484762f29660207751c131a4b3420d79d750751f7fb05f99aa6a14ec7f501a73142a5b68bbcc39d8ea0a504c0786c6548f615bdcd2345b0e)⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu4e  : Band 4 22 9 85841000000000000 2952917 3006916 2 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1584889,708738,3999999,1473992,15372,3,232142,2,⟨259143562419467539293259,1600681176273100283392,20692261039264750219284⟩⟩,⟨322124327645144663608421020,1203871538,(Aster71.Swell.mesh18 625357 10 1 269876074 24094401 [13156534,9319316,6291089,4219413,2876232,2013328,1446314,1066814,804665,622534,488441,389201,317508,259949])⟩⟩ Kq
theorem nu4f  : Band 4 22 9 85841000000000000 3006917 3044916 2 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1654038,745057,3999999,1546662,16286,3,240724,2,⟨315883253343789149075320,1831345043800168999031,25357565650775057340068⟩⟩,⟨386826116738320854602352091,1264137546,(Aster71.Swell.mesh18 460182 7 1 276821168 25956164 [13968911,9761446,6506653,4324253,2930016,2038042,1460536,1074704,811278,623089,490007,392280,315930,260270])⟩⟩ Kq
theorem nu4c  : Band 4 22 9 85841000000000000 3044917 3082916 2 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1571133,711951,3999999,1487540,17026,2,233816,2,⟨270822177294506197256074,679481739294859783207,15416228973671276550734⟩⟩,⟨330519427109643306796517279,1209122186,(Aster71.Swell.mesh18 533963 6 1 278373649 46560338 [20126505,11597016,6636715,3968284,2503874,1663838,1152615,828580,614142])⟩⟩ Kq
theorem nu4d  : Band 4 22 9 85841000000000000 3082917 3146916 2 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1525218,695824,3999999,1342981,11147,2,231330,2,⟨201241962637642938681928,2880641804585538522820,9366322949071329279842⟩⟩,⟨300894114564769177689410554,1182298690,(Aster71.Swell.mesh18 86978 1 1 274680505 45106634 [19671270,11415189,6564870,3937309,2490039,1654927,1148059,825757,612292])⟩⟩ Kq
theorem nu2V  : Band 4 22 9 85841000000000000 2903890 2952916 3 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1504697,657399,3905193,1178777,4249,0,233833,3,⟨123556515626654269951467,4816959619934336820621,0⟩⟩,⟨239455138338750161617895785,1118124199,(Aster71.Swell.naa6 42 22411 256916719 2359882 22411 0 2 4261280 0x7071a4d1f0e5fc5204cf8c6a7815ea752740933b102427cf8f67c159c5222e1a28eaaad13facfb48c683b13d64fca7dcfeda35c5f15bdd566e0d283f5210f2e3eca28fa3b3453160c25078f76f42180055b6693ebccbc45320382e0f5b40d436b5aa2ccb1cd7da1dacee6d2d018b901b312180)⟩⟩ Kq
theorem nu2X  : Band 4 22 9 85841000000000000 2952917 3006916 3 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1602733,706239,3999999,1250213,4200,0,251058,3,⟨158805463682785548075894,6492636216854762398367,0⟩⟩,⟨318953554083435374027234699,1199816313,(Aster71.Swell.naa6 21 46059 274942256 10136048 46059 0 1 8057548 0xe01aa7210f5cef5e600f7c6dee58c32b23523a5acfb8c65c060224a26c209886d9e8483706a3729704ff4787cd100e37f86abcc7b95b8f071aca20c)⟩⟩ Kq
theorem nu2Y  : Band 4 22 9 85841000000000000 3006917 3044916 3 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1522566,676971,3999999,1193836,4296,0,238749,3,⟨134465196216631318870740,5247130843294513389069,0⟩⟩,⟨278158525894626147709947014,1151153634,(Aster71.Swell.mesh18 253864 3 1 275025824 39541749 [22869478,11227690,6505753,3921914,2486215,1656259,1151545,827195,614536])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu2W  : Band 4 22 9 85841000000000000 3044917 3082916 3 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1437829,645051,3796991,1135773,4485,0,225532,3,⟨111152682658796019108367,4140187534637261395591,0⟩⟩,⟨226950361013974306014737569,1096723673,(Aster71.Swell.mesh18 241894 3 1 258487980 40661277 [18912467,10675552,6179253,3721937,2358100,1570416,1091674,783983,582418])⟩⟩ Kq
theorem nu3z  : Band 4 22 9 85841000000000000 2903890 2952916 3 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1518740,670632,3999999,1365839,12446,3,223029,3,⟨196390563992574519384629,2112675300477164504882,14332439538183937481153⟩⟩,⟨258727720735665707142296173,1140671800,(Aster71.Swell.naa6 29 32449 257474961 6600071 32449 0 2 9202758 0x1aca1736757573d9f4bdc45357de66cbe509a8dc6d60033add9c62f39bdb9dd363956ad28e6bf4b98872a5a4b1f14e25e7a17fc728d78e6e57aff9175e985958b6234fdc0587a85695eb12e043f28652c5a8913)⟩⟩ Kq
theorem nu3B  : Band 4 22 9 85841000000000000 2952917 3006916 3 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1695934,754846,3999999,1454599,10270,3,258076,3,⟨271778872845580531493866,5318921121151644945649,16711786461973987140961⟩⟩,⟨405674749945366797537176919,1280470882,(Aster71.Swell.mesh18 590749 12 1 275079088 14599708 [9023728,7204639,5468190,4047377,2978583,2205859,1654335,1259837,974826,767114,609888,493770,404066,334411,279622,236015,200920,172388,148976,129596])⟩⟩ Kq
theorem nu3C  : Band 4 22 9 85841000000000000 3006917 3044916 3 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1631793,728249,3999999,1312737,5074,5,248782,3,⟨193122292139395634096007,6860303204437682566310,12410532106446101854453⟩⟩,⟨365671275878608332362699349,1236284902,(Aster71.Swell.mesh18 91031 1 1 282476971 47856527 [20728186,11785109,6714955,4004300,2523489,1673395,1159141,832874,617115])⟩⟩ Kq
theorem nu3A  : Band 4 22 9 85841000000000000 3044917 3082916 3 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1637733,734912,3999999,1301998,4752,3,250230,3,⟨190754554808594131431616,7186521473811286907347,7115986096290405005104⟩⟩,⟨376757921629625129213235561,1247315180,(Aster71.Swell.mesh18 91864 1 1 285016270 47229672 [22185198,11850487,6736210,4011114,2525512,1673776,1158966,832526,616743])⟩⟩ Kq
theorem nu4g  : Band 4 22 9 85841000000000000 2903890 2952916 3 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1581539,700199,3999999,1527025,18412,3,230190,3,⟨276957262765628994210024,179427696192698534289,24143956127340215126394⟩⟩,⟨310872442757909882840553530,1189755213,(Aster71.Swell.mesh18 803169 13 1 268469574 23640925 [12960009,9215633,6242026,4196615,2867674,2008427,1445886,1065487,805888,621873,489948,389663,316862,260334])⟩⟩ Kq
theorem nu4j  : Band 4 22 9 85841000000000000 2952917 3006916 3 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1535948,683210,3999999,1431221,15034,3,224901,3,⟨227706083984757790824837,1316446141255502858498,18239690224274528533231⟩⟩,⟨278278768407342235784672641,1161512370,(Aster71.Swell.mesh18 267343 6 1 261462512 12547974 [7909908,6434483,4981882,3755874,2804776,2102768,1591762,1220925,949992,750849,598991,486289,398830,330674,276912,235085,198366,171260,148112,128927])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu4k  : Band 4 22 9 85841000000000000 3006917 3044916 3 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1580341,707804,3999999,1444688,13932,3,234161,3,⟨245989321612220441986618,2201603089881333504753,18670182619427843226822⟩⟩,⟨320263767928239436938347416,1202310503,(Aster71.Swell.mesh18 437173 7 1 269643213 24051415 [13136457,9309098,6283130,4215733,2876045,2010115,1445449,1066227,806348,620150,488207,391165,315236,259833])⟩⟩ Kq
theorem nu4h  : Band 4 22 9 85841000000000000 3044917 3082916 3 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1540235,695746,3999999,1469766,17279,2,229883,3,⟨253677391310451284508606,360699374394057475041,14658746947825516106051⟩⟩,⟨297587874421755885259553428,1182231852,(Aster71.Swell.mesh18 184168 3 1 266976703 23470393 [12873838,9157735,6204874,4175283,2851634,1998107,1438607,1060190,801927,619896,485463,388833,316414,258014])⟩⟩ Kq
theorem nu4i  : Band 4 22 9 85841000000000000 3082917 3146916 3 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1465526,668691,3388871,1281380,9749,3,223468,3,⟨168448115364584867688755,2807487815597621169817,10966238230792760097841⟩⟩,⟨245123383417401960915277023,1133146930,(Aster71.Swell.mesh18 531019 9 1 241416404 23966861 [12673503,8710445,5723838,3762582,2529189,1751318,1250833,916168,690130,530860,416334,332125,268963,220733])⟩⟩ Kq
theorem nu2Z  : Band 4 22 9 85841000000000000 2903890 2952916 4 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1472223,642536,3844227,1154563,4170,0,234873,4,⟨113414213691137665524550,4400891167186826411889,0⟩⟩,⟨217313569124268094223805410,1093036621,(Aster71.Swell.naa6 83 11338 251612648 461746 11338 0 2 1123098 0x3f26ff190e946b54359941736178218862b65439ad59793d4a0b98db0b3d9e8c65da9000fe641915e404206e61a4098dc82a3303bd358bbf26ac8a7f2b34f9b77ad693f4365874f687a1e8fb894592a655a0f4987f16934529b2f6046a87254ff0dc542b6dcb823c95820232044b22ef013708d05da119289da78ae2c60462a4b857187b8e58acb5007d2890f3af99bacbab8e8df981d0947215b5bb07f8b0a901c800e1078f4380990c4b9806b9afc9fb18ae995aa5a76203e20ad5c7412237fcb82e6456fb0930f1bffd628e50a96f)⟩⟩ Kq
theorem nu21  : Band 4 22 9 85841000000000000 2952917 3006916 4 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1539805,676140,3999999,1205902,4314,0,246079,4,⟨136459098668158670768205,5369248475720496520970,0⟩⟩,⟨268729783001104531604776614,1149855272,(Aster71.Swell.naa6 29 32716 264857955 5238435 32716 0 2 8713040 0x5b58c8b32cffd068ed0b250665e9d0526f1fa6ecc00db212aa1c15f0e5b072b420f1da7e54217fc6bd8f34ab94d068537eed7c1ec85bae0847f674f2a2ef3a13d30fa406192914690302881fce23f523c76fd0)⟩⟩ Kq
theorem nu22  : Band 4 22 9 85841000000000000 3006917 3044916 4 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1509375,669207,3999999,1184225,4301,0,240262,4,⟨129633941327124849759442,5009962113254888138948,0⟩⟩,⟨261722551848164690508395378,1138278472,(Aster71.Swell.mesh18 826667 14 1 266990029 18763852 [14131244,10316730,6042068,4096234,2816846,1980618,1428175,1058263,800223,617208,487556,389112,314671,260607])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 38000
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu20  : Band 4 22 9 85841000000000000 3044917 3082916 4 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1531357,684212,3972991,1203514,4427,0,243083,4,⟨139719342264467575253898,5404730505459044583180,0⟩⟩,⟨288066673128752213248445646,1162966021,(Aster71.Swell.mesh18 171053 2 1 274440352 41549819 [21873888,11279272,6507723,3913006,2476390,1648991,1142840,824155,609425])⟩⟩ Kq
theorem nu3D  : Band 4 22 9 85841000000000000 2903890 2952916 4 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1571118,690535,3999999,1408854,12824,3,240282,4,⟨221720607657099663085587,2379311575961891603850,16160707593444514640519⟩⟩,⟨290414307968615546079931196,1173753984,(Aster71.Swell.naa6 29 33412 261420833 6903678 33413 0 1 4792556 0x29fbc02f75b4d860a3cd149d34c552f9cdac81a86d914a10573e3370ee2c7601082b853d7aca2d71098c9db5d81fe86b8ced179be7e5a81e242717e55b12b8b3e8fe7b2340932b356c798d952b377a44)⟩⟩ Kq
theorem nu3F  : Band 4 22 9 85841000000000000 2952917 3006916 4 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1471206,648334,3999999,1192400,5735,2,230186,4,⟨127855619144567871054698,3984811996055142287729,3949129719600350342853⟩⟩,⟨228060253900340869227864327,1103654997,(Aster71.Swell.naa6 29 31371 253211132 6259314 31371 0 1 4386225 0x37fd60db15142aae8170cfebbd357f1be3bcfe40b95077ed93eee5d366a8c14dc22757d3ee5688a7867f2c641c767d57bc38fa8d2efc8680a841aaac4fa2ababd040bde232c56bc9a77ba95c8f8888f)⟩⟩ Kq
theorem nu3G  : Band 4 22 9 85841000000000000 3006917 3044916 4 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1558289,694328,3999999,1259652,5898,2,255344,4,⟨162605099559600606588851,5236177680311604330436,4930171753286403906947⟩⟩,⟨298976244005607048534731083,1179964687,(Aster71.Swell.mesh18 796435 13 1 267098441 23364992 [12833241,9142089,6202389,4175242,2855672,2001310,1441426,1062548,803865,620424,488881,388850,316234,259834])⟩⟩ Kq
theorem nu3E  : Band 4 22 9 85841000000000000 3044917 3082916 4 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1510799,676028,3999999,1210678,4872,3,235456,4,⟨141329655051245014508138,4971243540484123268337,5699293180314375470524⟩⟩,⟨275022181607411863946181300,1149547202,(Aster71.Swell.mesh18 169007 2 1 271114793 43001068 [19327153,11210146,6495623,3916232,2482578,1654872,1147743,828086,612556])⟩⟩ Kq
theorem nu4l  : Band 4 22 9 85841000000000000 2903890 2952916 4 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1518599,668894,3999999,1472087,17974,3,224659,4,⟨235627696925721205705665,16078518613557353306,20669567604320569319519⟩⟩,⟨259421252524192355447897718,1137801825,(Aster71.Swell.mesh18 87247 2 1 258955373 12135742 [7683900,6277741,4881608,3696267,2770138,2083706,1579295,1215155,945074,748523,597648,486570,397397,331544,275816,235113,198446,172437,147162,130129])⟩⟩ Kq
theorem nu4o  : Band 4 22 9 85841000000000000 2952917 3006916 4 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1549321,687504,3999999,1440771,15020,3,232136,4,⟨233684296616138035809262,1400021895053282077752,18617152660667675770780⟩⟩,⟨285784047879861232087216729,1168658813,(Aster71.Swell.mesh18 627721 14 1 262370170 12664496 [7974574,6480358,5012561,3773002,2817031,2109916,1596308,1224881,951027,751214,600980,488053,398335,331084,277232,234271,200700,170360,148247,129041])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu4p  : Band 4 22 9 85841000000000000 3006917 3044916 4 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1544321,690882,3999999,1409233,13490,3,236150,4,⟨222920463243434079166495,2045595828731962267004,16833455916492426163523⟩⟩,⟨288814565711551289766063322,1174216127,(Aster71.Swell.mesh18 90115 2 1 262779547 12771833 [8031279,6519277,5034156,3787142,2822770,2113974,1596739,1225281,950964,751950,599605,487653,397946,331775,275847,235031,198295,172252,146956,129922])⟩⟩ Kq
theorem nu4m  : Band 4 22 9 85841000000000000 3044917 3082916 4 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1552380,698438,3999999,1473656,17021,2,232591,4,⟨256808496679049450048739,513864004539139777766,14672020597816356340110⟩⟩,⟨303388924988499049242888378,1186727785,(Aster71.Swell.mesh18 493015 8 1 267634820 23594584 [12930874,9192199,6223522,4184636,2858451,2001715,1438878,1063762,803026,619640,487112,389294,315701,259374])⟩⟩ Kq
theorem nu4n  : Band 4 22 9 85841000000000000 3082917 3146916 4 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1657823,752199,3999999,1475241,12285,3,246653,4,⟨286982487893960832822437,3847726107385776014929,19801011402063357543987⟩⟩,⟨398900537572533133996022351,1275951698,(Aster71.Swell.mesh18 995557 15 1 277990757 26343278 [14132728,9844324,6546932,4340348,2937255,2041023,1462659,1073940,811157,622818,490752,389824,317770,258917])⟩⟩ Kq
theorem nu23  : Band 4 22 9 85841000000000000 2903890 2952916 5 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1460782,636677,3841457,1145517,4144,0,245211,5,⟨109762712840595977335965,4242529647773619925509,0⟩⟩,⟨209231600472305893894808285,1083296007,(Aster71.Swell.naa6 177 5335 250474546 23924 5335 0 2 251284 0x1e186e56d73a091bd6ce800c7ca768b69eb73f950597494368d975a5f1e18fb505fdf86bd0941941fe4b842e7dac222f53fbc3aabbc47acc2d3a895ff86b24f3b4b2565c306d0258222f4af962d580901988fbfbef700dea09fa3a1ac326992673f65e101059fb150c9af0780b9db4df2773832c52307f5234b59104fcb94b1dd05a641799768f88f6d89b9e2256b266b59822ec50e3c553257692002c7d20a3452fc00bccc072d9eaeb8303343a420735929c35e96f77331cc7584dc169261373cee5f5e93b5e1d8a0f635b43ee96f3c68abdc681d7d81bc7df2d7fbd60654b0d4fbec4a77addb67a3360543269eefa5f480280aa9de625b3d41e451c98359dfa4f3ff48cd1a274fae41ea8a15403038c36b04c43eb91372e0fa403df0e622d5fac6c22f91c79ed3099914d4ee08d034bdf5eba7745f839fd5fcfb0fcd369e9e0ed2077034256fcb2cb03220c400b0d61b908bc0c6a236a78eceff63034f56c19fc36fd4c826e967457d268d1f9f71db8306b3e2fd3587fc2b3a2d34adcc7f4322579629a22456335a916210)⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu25  : Band 4 22 9 85841000000000000 2952917 3006916 5 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1530778,670455,3999999,1199043,4301,0,253856,5,⟨132918785571163798890722,5198749650262796205387,0⟩⟩,⟨259078662030315943959325336,1140430565,(Aster71.Swell.naa6 42 22856 263028416 2372410 22856 0 2 4292706 0x961961dbecd3c9f8387c115bf63ed2b3daa8b7ea1eced1a3c3e2d70c9455fc143c6282ba830e9ce41b721dced649cbfa3a36535611317afce2e5163a6629e88b5000b3d5282574c903c138751a7de6ba164ea2df3c1761983528b0c60c149429bff4f7fe048a0b8e939c22c1d3208c5fc3e3d2)⟩⟩ Kq
theorem nu26  : Band 4 22 9 85841000000000000 3006917 3044916 5 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1549595,685195,3999999,1214332,4332,0,253524,5,⟨142901006559910715050734,5555095914144598769783,0⟩⟩,⟨287231286765713230993476500,1164846740,(Aster71.Swell.mesh18 181375 3 1 270587594 19363183 [14580918,10602629,6146383,4151291,2842888,1995804,1438923,1061488,803502,621460,486904,390117,317537,258996])⟩⟩ Kq
theorem nu24  : Band 4 22 9 85841000000000000 3044917 3082916 5 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1541377,686157,3999999,1210740,4419,0,249780,5,⟨142403636954296003893087,5503367932522615992785,0⟩⟩,⟨292878697373118904241576277,1166400815,(Aster71.Swell.mesh18 600387 7 1 276093686 41295290 [22220057,11328638,6543494,3937251,2493862,1658319,1153061,827982,616032])⟩⟩ Kq
theorem nu3H  : Band 4 22 9 85841000000000000 2903890 2952916 5 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1540920,673717,3999999,1381429,12560,3,242383,5,⟨203310948676752382622527,2158709905985553619602,14783739433773619266520⟩⟩,⟨263951017310484208537234438,1145859172,(Aster71.Swell.naa6 42 22967 257352723 3146027 22967 0 2 4839916 0x562455dd2d4e78a811b18b047ee75811960d426b314e4aeb61216d918436492cb22d659915b75e316b8936738e09080d920860c3cf801ee2b71dffafe74cf999b4cb63278ed3a7fb39f6fe31e967a7aeaf45b71722d33c26e3d910bfdfd0ef4d99318db9d6cb5830980308019799a14c4e6726a9)⟩⟩ Kq
theorem nu3J  : Band 4 22 9 85841000000000000 2952917 3006916 5 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1557713,683902,3999999,1336129,9502,3,245841,5,⟨189424396517152624716921,3581025252427667686630,11658380828105965090164⟩⟩,⟨280455048796457295603765390,1162746386,(Aster71.Swell.naa6 29 33092 260192164 6799834 33092 0 1 4727450 0x1c9e3123d7689ff286cde8720deb49a5cbdf6af8eba8d5e5a3fe032150f99b2184ca79cd9de8bc28bed2ed1d2343b0d3b6fe8c9c08ee9fd08392258af590b72f18d89e0e7c987c63b18faaf1a71a840e)⟩⟩ Kq
theorem nu3K  : Band 4 22 9 85841000000000000 3006917 3044916 5 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1342661,596016,3999999,1100752,5597,3,218653,5,⟨93100066834674824849745,2726671359554905436674,4489107998422677485298⟩⟩,⟨168347504624366033973445475,1016722928,(Aster71.Swell.mesh18 736255 14 1 246799008 18618950 [10644011,7881206,5540835,3837774,2681367,1907055,1386539,1033675,785155,607646,481284,384893,311766,258551])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu27  : Band 4 22 9 85841000000000000 2903890 2952916 6 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1474533,642302,3787780,1155243,4111,0,269101,6,⟨113607176840074218545052,4414575562044367003988,0⟩⟩,⟨215531870704534856611915631,1092278415,(Aster71.Swell.naa6 252 7556 250067100 38644 3778 285 2 126992 0x611afdc207461c24b2c10d016eff57b89a58db0f961305335a38b97179149055b2030d14204368dd83872de07852ed7ecc59383b2aff055ed4e32674f156e847a4eea7b5a4f2d8a8df7f54816579b6c18d42f07439362727fbf531e2f40bb821a7b05634887d2d06842ef902e1b32761cfe09898fa23395bc0c855475191cb2506690b141afc1cc9fdb13469b0cc1c1353bd7f74f1282a81a110d787c74534f233bf7dc398c760cbd4a48f9331df556b42c25609bc4d6e782b7208a21292e53168944d5ba7e4682c6c6ad29bfc179420a1643257a926cce26fb5e33747b2746170940fc7e54ca4c042f09ebf9c2705f9fa52a7b43fba0c0515d12283e84cfa40c4ae6789ed89eaa5b4ac90b1ffb7e4a2254427ac623cf1374620584a29896a06a0f3f112e4da2b2b1053c019d13f2731320e5bb58d1640b633acdb96de64b9fca9a1c35cba074abb3a06ac4a47b9dac721bd87dfc2edd7e2d2a72b412c00827cb8e37e2e6a288a2ac77557fc7d658c1ac0f7b74ce2441c77d9f42b632c95be2a00ff37244af1586ef02c1ecef565b346b28652c940a07db738b59951d429d00c6b5e65b3cda4776b9a45d76a799c77b958620134fcd7f59b5f746273d1b7c314cad8e4b097c8edf135034a3ea4c720bc54b9d59eb345a216dcacaa4bbc81981414412ba4fead517042489f5e2420bdd86a0ba038f75739d64218a6c7fe6f72fb66055e5f6fa3e6a431e5143aa11cde047753f6a12fa)⟩⟩ Kq
theorem nu29  : Band 4 22 9 85841000000000000 2952917 3006916 6 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1513383,661491,3999999,1184851,4219,0,268894,6,⟨126494114203806810210107,4943250188943748825997,0⟩⟩,⟨246889382478450373258239332,1125557546,(Aster71.Swell.naa6 42 22550 262080045 2281837 22550 0 2 4146984 0x25bd3e1a478aad9c95dd24be6c44bc30497fde1fb626d57bdbccbdca25e70b1601be0333cafc52d89e761ff1bcd8206b99b2d3eb055718ef6dd967473a6ae836e4f21ddc0dcf4c70f8e1d40737660c7490320951f6d1c0ddff11ad204baf0a735e71d189cb1d7d1faae23f4594997ad9748719)⟩⟩ Kq
theorem nu3a  : Band 4 22 9 85841000000000000 3006917 3044916 6 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1492420,657611,3999999,1173162,4381,0,257845,6,⟨123691596879700019199322,4652586893033758297541,0⟩⟩,⟨243510367859568100348858195,1119061360,(Aster71.Swell.mesh18 857753 20 1 260937858 9881627 [7593379,7600808,5219552,3645604,2741986,2064762,1568122,1208106,941523,743510,597635,484138,396397,330822,276346,232602,200276,171144,146986,129990])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu28  : Band 4 22 9 85841000000000000 3044917 3082916 6 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1539402,683209,3999999,1208937,4399,0,260423,6,⟨141005610882556832174889,5430418574005527089478,0⟩⟩,⟨289170730488601959783016409,1161524692,(Aster71.Swell.mesh18 85401 1 1 275649033 40899085 [22251540,11297124,6534258,3933058,2492931,1659237,1152160,829262,615183])⟩⟩ Kq
theorem nu3L  : Band 4 22 9 85841000000000000 2903890 2952916 6 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1539936,674522,3999999,1377420,12394,3,270631,6,⟨202341861066848478112881,2220320812011269340442,14610256591500425460108⟩⟩,⟨264626381782314950686416175,1147184536,(Aster71.Swell.naa6 42 22995 257449055 3152846 22995 0 2 4849704 0x5a62a284ca76d2dfcb0208d3abb04a4a279984bc90206236ab9bfd311d6495c4faf885e37f51bdfc451e0e03e1541657c2ea1e5a795bfa0edbbfb6dfa4129dfce5722e2732ceb29c9a1a99af0e89975da98fbefefb009c794dfca4562ad7e3186c143d0f323f0b4f689fdd4f6e6900b7b42c4bf0)⟩⟩ Kq
theorem nu3N  : Band 4 22 9 85841000000000000 2952917 3006916 6 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1568208,689291,3999999,1347502,9684,3,268042,6,⟨196044401047685227824171,3636211852320008323867,12153761489161071116816⟩⟩,⟨288667475133847706382756822,1171687782,(Aster71.Swell.naa6 29 33352 261183035 6884446 33352 0 2 9560994 0x4e3dbb438e505bee3e2e390dd7d0701344215accbe47e474e7418ed3d7cfd7cc3718cc91ed824809bb8c0c96844e56ad074844a51ff94d2f755b1149205859a7b458f9354e4cc4cc03d1a2b60eda18237547247)⟩⟩ Kq
theorem nu3O  : Band 4 22 9 85841000000000000 3006917 3044916 6 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1515395,669868,3999999,1219439,4868,4,249931,6,⟨141562324563224233686685,4912829219316797565050,7465315101068932396535⟩⟩,⟨260231043579968091708408113,1139396124,(Aster71.Swell.mesh18 43687 1 1 259998616 11361192 [8355787,6440703,4888967,3699077,2772666,2083519,1580395,1214125,945866,747297,598429,485320,398232,330312,276705,233907,199380,171253,148130,128964])⟩⟩ Kq
theorem nu3M  : Band 4 22 9 85841000000000000 3044917 3082916 6 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1577665,704548,3999999,1263561,4821,4,272130,6,⟨166849816408497305429801,6019564682903317367843,8520258309281339700339⟩⟩,⟨316050144870980687771466314,1196922130,(Aster71.Swell.mesh18 62166 1 1 270483883 22485394 [14449911,9276357,6264807,4207034,2871128,2009293,1444691,1065938,805231,621226,488292,390193,316403,259933])⟩⟩ Kq
theorem nu4v  : Band 4 22 9 85841000000000000 2903890 2952916 6 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1507893,664589,3999999,1462040,17864,3,258480,6,⟨229614668352787374908513,291495667132939009,20140895308134810857186⟩⟩,⟨253080041110314460516393268,1130648034,(Aster71.Swell.mesh18 823512 19 1 258088300 12017710 [7618830,6230088,4852578,3676807,2759585,2074951,1576797,1211462,944271,745314,598848,484970,398024,329145,277692,233885,199380,170195,149223,128990])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu4y  : Band 4 22 9 85841000000000000 2952917 3006916 6 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1525649,674887,3999999,1424051,15054,3,255829,6,⟨220794453860659895832658,1183383213668136022520,17721462859222600223621⟩⟩,⟨264920936386494884726821013,1147725838,(Aster71.Swell.naa6 29 32655 258238121 6667055 32655 0 2 9286700 0x228ada16ef524088c76e2ecafc41776d61184e6443689456d16b4f596323f95cdf651230ab7367ba3f3c09d2ac4f233993513cb1023ff0c0d1f57e38d1d5785d63d1220e4d9b6a7f716f137477dd8790b1b5ad5)⟩⟩ Kq
theorem nu4z  : Band 4 22 9 85841000000000000 3006917 3044916 6 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1578981,702910,3999999,1451749,14329,3,257688,6,⟨246632130972727509113841,1942843713191552697590,18956126355689191098227⟩⟩,⟨307293088084119771756846667,1194222335,(Aster71.Swell.naa6 29 34011 263365128 7108932 34011 0 2 9839018 0xae420f87e8c64e60f81a09b9c69cd4a591bfc538191e4862d834af938affcbddb7c719496c04efbe3341c088c8a03b61347fd116ffd41b06f38523e331f7d835864f4b8a2c398d07a370fa8d34ad2513638b647)⟩⟩ Kq
theorem nu4w  : Band 4 22 9 85841000000000000 3044917 3082916 6 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1572855,704213,3999999,1432101,13442,3,253433,6,⟨242085285450882102245653,2161836449789406537390,17978396730053238966216⟩⟩,⟨307808731007181808706769257,1196348710,(Aster71.Swell.naa6 29 34074 263433655 7134622 34074 0 2 9869812 0xbdf7536c5fe59233c9e80f0a6d757f7a61a08d9565ae208529ec941e8b70e146b69cb668d61a87077abcb6637b9846df687ca7d49c552585abc183d439e3101e89021b613c4cf1aaee65633cfef349d620591ad)⟩⟩ Kq
theorem nu4x  : Band 4 22 9 85841000000000000 3082917 3146916 6 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1520654,684715,3999999,1340914,10681,3,239255,6,⟨195813170420288766015113,2877546972191774773415,13090657553038417848917⟩⟩,⟨277922543096634549037539490,1163932820,(Aster71.Swell.mesh18 446553 10 1 261389305 12608237 [7940355,6454157,4991198,3759079,2807321,2101298,1590512,1220492,947644,748560,598871,486349,396942,329934,277330,232404,198939,171907,146666,128597])⟩⟩ Kq
theorem nu3b  : Band 4 22 9 85841000000000000 2903890 2952916 7 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1477868,646252,3642958,1152755,3823,0,318339,7,⟨113886667643066227863930,4582431116878611951339,0⟩⟩,⟨221468836571794750917151851,1097834962,(Aster71.Swell.naa6 42 22031 249509668 2219988 22031 0 2 4094236 0x14679c48ad458e8d942aca39479c37429dc7057dba781bf81055820d42f17b9524d3b0e069e6e84da684a9aed52ba916f111471fa9c41962fefd0f851e04a4628c2d7b4d798d4bca9314c6fa008dc80662cec5ce8f924d042e45691b35592001e3f109df3d243ac7783cf0aa70523330391290)⟩⟩ Kq
theorem nu3d  : Band 4 22 9 85841000000000000 2952917 3006916 7 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1537654,673659,3941942,1201975,4177,0,312104,7,⟨134824295992683874822924,5326387037851401779686,0⟩⟩,⟨263178603808726949842861037,1145357298,(Aster71.Swell.naa6 42 22965 263125133 2341469 22965 0 2 4271872 0x82252a8d4464cb31425a07d0bb00591a6923df4f1f748069b8c3bd919401f81896acbb8f9fe4e9114dc183979196fc640d85b4c93303413a8f5e821e0b0e1fea2870e1b0aae467df28d5bfa9791f4405c7e298d9c498963151b6db9a4caa7744125e3f818a2ec7bedcdcbe617501082753f801)⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu4D  : Band 4 22 9 85841000000000000 2952917 3006916 7 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1525518,676401,3999999,1426145,15163,3,298723,7,⟨222679058194480740707153,1139361342598975854038,17926106143471772849285⟩⟩,⟨269020899036663860187982916,1150225018,(Aster71.Swell.mesh18 529357 12 1 260229760 12353437 [7803319,6360070,4934579,3726602,2788874,2093025,1586017,1217495,947915,749572,598207,485804,398529,330496,276809,233965,199405,171259,148123,128946])⟩⟩ Kq
theorem nu4E  : Band 4 22 9 85841000000000000 3006917 3044916 7 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1507054,669487,3999999,1370856,12949,3,278767,7,⟨198508368911402867954236,1860092941127834549954,14817665326621214613782⟩⟩,⟨256056331646398639582752505,1138730805,(Aster71.Swell.naa6 29 32394 257073123 6587763 32394 0 2 9185206 0x19c66a1577e1aecfc301796d59ec2b415ac77e55ce2b9d40fb9ec6af182c095311a2979613d8e62f986b09cc8e7f5d60a0a15239d6b1cc3aceba5945b4b97effcdb496ea40e018d47162129ebafa4797263a2f5)⟩⟩ Kq
theorem nu4B  : Band 4 22 9 85841000000000000 3044917 3082916 7 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1555501,695499,3999999,1412922,13129,3,278562,7,⟨229796924107529294874632,2113731174217861762822,16939871468798149468278⟩⟩,⟨294095263655677349816546699,1181886420,(Aster71.Swell.naa6 29 33653 261834749 6996497 33653 0 2 9697400 0x73f03856a4ed06359daab06fd6fea9d886e09d26b42772309fff8bee1d5f6cab65f28803d5cb415f65c1242baf47d0a3e1d4b632034c244cbc7a15e35bc86f8c8f557dc14a97f3b4129389db7cd66be56945ed0)⟩⟩ Kq
theorem nu4C  : Band 4 22 9 85841000000000000 3082917 3146916 7 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1571948,708945,3999999,1390940,11271,3,266375,7,⟨226493312254698273209049,3194126938956011553289,15315727851411989697040⟩⟩,⟨313776602074496476047873059,1204160442,(Aster71.Swell.naa6 29 34303 264097516 7215973 34303 0 2 9969606 0xfb74a51d68eace1c538a28c994b67ec304aefbf151246970b16261811e2c35d85d98e8084afb2a935872526dac15b80104532dd982c1ccb692841d7ec8ec93c88bf47c585578bac5bb562700ba680dbccc8d473)⟩⟩ Kq
theorem nu3f  : Band 4 22 9 85841000000000000 2903890 2952916 8 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1416473,621163,3681003,1111427,4038,0,310569,8,⟨98580687812281820714656,3783577410367265147237,0⟩⟩,⟨196473748322812823387890135,1056410012,(Aster71.Swell.mesh18 822127 15 1 246463149 17758667 [13227930,9194998,5599546,3791515,2605346,1829837,1321575,975629,740099,569894,450286,358216,292598,238561])⟩⟩ Kq
theorem nu3h  : Band 4 22 9 85841000000000000 2952917 3006916 8 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1493642,659796,3846531,1169242,4155,0,329886,8,⟨122415295313492037224875,4803501385244024697318,0⟩⟩,⟨247623179046140603721302854,1121639601,(Aster71.Swell.mesh18 407521 7 1 260585082 18587856 [14017861,10304740,5916015,3994448,2737536,1919429,1383461,1022219,774076,595825,469437,376383,303396,250204])⟩⟩ Kq
theorem nu3i  : Band 4 22 9 85841000000000000 3006917 3044916 8 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1521909,672565,3999999,1193076,4280,0,336270,8,⟨133623670111119055646544,5110730416686700341651,0⟩⟩,⟨268348789995106724570095544,1143876190,(Aster71.Swell.mesh18 949503 16 1 268172813 18742308 [14159524,10581664,6065141,4109607,2822913,1984698,1431727,1058911,801348,619059,487091,389550,316082,259804])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu4G  : Band 4 22 9 85841000000000000 3044917 3082916 8 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1500900,675273,3999999,1383654,13659,3,337624,8,⟨209490247004744973009301,1472120243118685315585,16023675987488066515397⟩⟩,⟨263897824576971256334619727,1148257946,(Aster71.Swell.mesh18 88079 2 1 259573178 12343667 [7794326,6351743,4925489,3719864,2781713,2088710,1580883,1215057,944187,747326,596368,485327,396237,330491,274867,234266,197691,171766,146563,129597])⟩⟩ Kq
theorem nu4H  : Band 4 22 9 85841000000000000 3082917 3146916 8 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1562560,707009,3965988,1412414,12628,3,326910,8,⟨235814111326352072917316,2502512209327002756225,16968714962003401218463⟩⟩,⟨312029888379118054737334480,1200696602,(Aster71.Swell.mesh18 184437 4 1 264432979 13303923 [8310763,6703592,5141635,3843214,2851138,2125821,1600516,1224130,949960,749265,596732,483824,396385,329420,273729,232079,197677,170759,145627,127659])⟩⟩ Kq
theorem nu3j  : Band 4 22 9 85841000000000000 2903890 2952916 9 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1412698,617352,3720225,1111492,4209,0,308664,9,⟨97987592330348470791450,3651973268793063297122,0⟩⟩,⟨197526561505149862962825520,1050367827,(Aster71.Swell.mesh18 77169 1 1 251532679 37604208 [18916833,10311774,6009711,3634704,2310752,1540973,1071438,771873,572997])⟩⟩ Kq
theorem nu3l  : Band 4 22 9 85841000000000000 2952917 3006916 9 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1449922,637681,3775487,1137053,4065,0,318828,9,⟨108580974328578792377208,4210212740244619794629,0⟩⟩,⟨222866468946294859864762105,1084461247,(Aster71.Swell.mesh18 79710 1 1 259521331 37240263 [21471208,10590169,6143476,3705103,2351336,1566246,1088178,783513,581413])⟩⟩ Kq
theorem nu3m  : Band 4 22 9 85841000000000000 3006917 3044916 9 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1525192,670734,3919875,1198611,4460,0,335355,9,⟨135011758749936855783230,5017994200151957772771,0⟩⟩,⟨271923915506302029391759046,1140327024,(Aster71.Swell.mesh18 335367 4 1 269550302 41254827 [20737129,11091889,6415093,3863081,2448096,1629445,1130438,815462,604180])⟩⟩ Kq
theorem nu3k  : Band 4 22 9 85841000000000000 3044917 3082916 9 0 1820:=by
 refine nab2 (δ:=3479) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1555059,689156,3999999,1223836,4592,0,344566,9,⟨148306199743933633995328,5527519350297994272375,0⟩⟩,⟨300387916903388028325707872,1171410631,(Aster71.Swell.mesh18 172289 2 1 275663158 42766960 [21087869,11365919,6559989,3945289,2497183,1662974,1152615,831224,614684])⟩⟩ Kq
theorem nu3X  : Band 4 22 9 85841000000000000 2903890 2952916 9 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1543023,680820,3999999,1428865,14170,4,340398,9,⟨226786697828360912848061,1571757747573563173473,22971742100529343607819⟩⟩,⟨298620732717905915165058301,1157595856,(Aster71.Swell.mesh18 510615 4 1 291123167 87666410 [26151243,11695140,5746838,3153628,1891334])⟩⟩ Kq
theorem nu3Z  : Band 4 22 9 85841000000000000 2952917 3006916 9 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1527768,677586,3999999,1377955,12679,3,338781,9,⟨205301015436817880132579,2076694690952819096474,15039981513945713546412⟩⟩,⟨291797126225213556511153799,1152191666,(Aster71.Swell.mesh18 381142 3 1 290142315 87150325 [26053308,11663882,5736323,3148260,1887343])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu30  : Band 4 22 9 85841000000000000 3006917 3044916 9 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1396409,619872,3999999,1173216,6884,4,309924,9,⟨118444615084050133838740,2819595842192024034576,8379161558498207966026⟩⟩,⟨207626326023771249782560213,1056340976,(Aster71.Swell.mesh18 116226 1 1 274929861 77452091 [24381597,11248398,5617149,3106078,1871815])⟩⟩ Kq
theorem nu3Y  : Band 4 22 9 85841000000000000 3044917 3082916 9 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1502021,670031,3999999,1286986,8905,3,335003,9,⟨169902681162587351853334,3228783445455543149664,10249928563369205686017⟩⟩,⟨268056729844191997615261724,1139607409,(Aster71.Swell.mesh18 502523 6 1 269656946 42667277 [18933960,11143414,6472815,3906492,2479175,1653548,1148319,826905,613649])⟩⟩ Kq
theorem nu4K  : Band 4 22 9 85841000000000000 2903890 2952916 9 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1495922,661661,3999999,1447714,16745,4,330818,9,⟨223886453720081278294846,322151728144020540939,24939501785822788319250⟩⟩,⟨267184581929762466158648234,1125762455,(Aster71.Swell.mesh18 372184 3 1 286055228 84436574 [25607755,11558664,5708186,3139421,1884229])⟩⟩ Kq
theorem nu4N  : Band 4 22 9 85841000000000000 2952917 3006916 9 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1526524,679452,3999999,1447054,15409,4,339714,9,⟨233487764461167038527152,1042760125051824369163,24737004433431156406272⟩⟩,⟨293871041200270441365359290,1155267449,(Aster71.Swell.mesh18 509589 4 1 290532787 87490351 [26098816,11672561,5735222,3146141,1887435])⟩⟩ Kq
theorem nu4O  : Band 4 22 9 85841000000000000 3006917 3044916 9 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1453274,645966,3999999,1413785,17011,3,322971,9,⟨204507555721762072962841,0,17637569477874484066936⟩⟩,⟨242664493921070105501641659,1099666717,(Aster71.Swell.mesh18 605593 5 1 281802560 81824175 [25147559,11441140,5671535,3123377,1880022])⟩⟩ Kq
theorem nu4L  : Band 4 22 9 85841000000000000 3044917 3082916 9 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1482085,664525,3999999,1406074,15426,3,332250,9,⟨212890280551090248012137,659951167232309045972,17362380187133748786991⟩⟩,⟨258508864802895452564253887,1130430928,(Aster71.Swell.mesh18 581459 7 1 268293192 42191648 [18775423,11076935,6443454,3894320,2473493,1647684,1147030,824318,613670])⟩⟩ Kq
theorem nu4M  : Band 4 22 9 85841000000000000 3082917 3146916 9 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1481153,668250,3999999,1350096,12512,3,334113,9,⟨193953023062143760848667,1780597509597521754480,14251307067265901510196⟩⟩,⟨262491832722176629044219473,1136577806,(Aster71.Swell.mesh18 334125 4 1 268942768 42552423 [18883756,11115082,6455021,3896237,2473685,1649223,1144245,824710,612020])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem nu3I  : Band 4 22 9 85841000000000000 3044917 3082916 5 1820 2100:=by
 refine nab2 (δ:=2529) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1351776,604177,3999999,1090670,4721,3,219352,5,⟨92508732191551116721330,3074198755460437860898,3950316173057993431945⟩⟩,⟨176131427512005451653029895,1030231568,(Aster71.Swell.mesh18 533097 10 1 248702518 18665576 [11178864,7987666,5597658,3866636,2693321,1914805,1390948,1034355,784891,610041,480318,383778,313782,257346])⟩⟩ Kq
theorem nu4q  : Band 4 22 9 85841000000000000 2903890 2952916 5 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1506373,664115,3999999,1460289,17832,3,236461,5,⟨228592085108298729362733,13914957302600573562,20054176965351406901238⟩⟩,⟨252299077803575014778004720,1129858951,(Aster71.Swell.mesh18 736301 17 1 257985878 12005030 [7611729,6225657,4848659,3673841,2759025,2075052,1575376,1211110,944030,745149,598728,484882,397961,330146,276607,232788,200415,171247,148137,128976])⟩⟩ Kq
theorem nu4t  : Band 4 22 9 85841000000000000 2952917 3006916 5 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1559523,691120,3999999,1448774,15045,3,243563,5,⟨238847652207647951560109,1452899163826467373742,18973016298204432809355⟩⟩,⟨289284913336738082542359051,1174672314,(Aster71.Swell.naa6 29 33441 261278169 6920132 33441 0 2 9603750 0x5880049e3a449e5623a3ee7f39ed3c7570374a10d8aa49394c0413747da2b6362bf566780e809f5e8e9e00ff77584cd43901a3c0f9e9ed7406aee4d54c0e3bd9d25ee1fad35ab04b029c192be6707631631f074)⟩⟩ Kq
theorem nu4u  : Band 4 22 9 85841000000000000 3006917 3044916 5 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1530467,685727,3999999,1375851,12339,3,233244,5,⟨207355618453911581414919,2395260478094783583786,15024711080222276806371⟩⟩,⟨277989011899135700651488623,1165645092,(Aster71.Swell.naa6 29 33180 259920600 6845756 33180 0 2 9508248 0x42b4e4523e61c7e393555cc4f09fe8b2cbe75bfc2cd5710c01124d18774e63a0c5bf78c872bd09f3be698bdd9e2268c9e6950b1689c8fed380f76e14bdbdd4de81d878508398c667ebc0df80c19f508ac4c43d0)⟩⟩ Kq
theorem nu4r  : Band 4 22 9 85841000000000000 3044917 3082916 5 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1593071,715211,3999999,1452913,13732,3,245497,5,⟨256938596520506892788735,2253840559683262631349,19182655842078203521806⟩⟩,⟨328507195198574360258742723,1214595140,(Aster71.Swell.mesh18 279865 6 1 267345726 13466861 [8410457,6781726,5201383,3887438,2882005,2148157,1618781,1237304,960119,757228,603068,488937,400561,331815,277664,235575,198681,171455,148226,128987])⟩⟩ Kq
theorem nu4s  : Band 4 22 9 85841000000000000 3082917 3146916 5 2100 2530:=by
 refine nab2 (δ:=809) (ε:=0) ?_ (nab0 Kq)
 unfold bought
 exact buy (Fare.wideInfo (f:=⟨85538546830,88365,355,6000086,213200⟩) Kq) ⟨⟨1514851,684441,3999999,1348505,11249,3,232258,5,⟨198923196285369716337784,2629877527680620695727,13721672267665413744729⟩⟩,⟨280004606639717393013999275,1163456007,(Aster71.Swell.mesh18 664310 11 1 264692765 22909548 [12621773,9017634,6133201,4137532,2835020,1988277,1432079,1057969,799962,616537,486750,388288,314964,258820])⟩⟩ Kq
end Aster71.Contact.GablePass19
end
section
namespace Aster71.Contact.GablePass19
open SlideBounds19
theorem no4p:Low 4 22 9 85841000000000000 2903890 3685415:=by
 apply Band.all
 intro gc hg
 interval_cases gc
 · exact(Band.line (x:=2100) (Band.line (x:=1820) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu2J (Band.height (k:=3006916) nu2L nu2M)) (Band.height (k:=3082916) nu2K (Band.height (k:=3146916) (na4P 0) (na4Q 0)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4R 0) (Band.height (k:=3391916) (na4S 0) (na4T 0))) (Band.height (k:=3532916) (na4U 0) (Band.height (k:=3610916) (na4V 0) (na4W 0))))) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3n (Band.height (k:=3006916) nu3p nu3q)) (Band.height (k:=3082916) nu3o (Band.height (k:=3146916) (na4X 0) (na4Y 0)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4Z 0) (Band.height (k:=3391916) (na40 0) (na41 0))) (Band.height (k:=3532916) (na42 0) (Band.height (k:=3610916) (na43 0) (na44 0)))))) (Band.line (x:=2530) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu31 (Band.height (k:=3006916) nu34 nu35)) (Band.height (k:=3082916) nu32 (Band.height (k:=3146916) nu33 (na45 0)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na46 0) (Band.height (k:=3391916) (na47 0) (na48 0))) (Band.height (k:=3532916) (na49 0) (Band.height (k:=3610916) (na5a 0) (na5b 0))))) (Band.line (x:=3600) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) (na5c 0) (Band.height (k:=3006916) (na5j 0) (na5o 0))) (Band.height (k:=3082916) (na5d 0) (Band.height (k:=3146916) (na5e 0) (na5f 0)))) (Band.height (k:=3391916) (Band.height (k:=3257916) (na5g 0) (Band.height (k:=3322916) (na5h 0) (na5i 0))) (Band.height (k:=3532916) (Band.height (k:=3462916) (na5k 0) (na5l 0)) (Band.height (k:=3610916) (na5m 0) (na5n 0))))) (Band.height (k:=3297916) (Band.height (k:=3142916) (Band.height (k:=3052916) (na5p 0) (na5q 0)) (Band.height (k:=3220916) (na5r 0) (na5s 0))) (Band.height (k:=3473916) (Band.height (k:=3383916) (na5t 0) (na5u 0)) (Band.height (k:=3567916) (na5v 0) (Band.height (k:=3654916) (na5w 0) (na5x 0))))))))
 · exact(Band.line (x:=2100) (Band.line (x:=1820) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu2N (Band.height (k:=3006916) nu2P nu2Q)) (Band.height (k:=3082916) nu2O (Band.height (k:=3146916) (na4P 1) (na4Q 1)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4R 1) (Band.height (k:=3391916) (na4S 1) (na4T 1))) (Band.height (k:=3532916) (na4U 1) (Band.height (k:=3610916) (na4V 1) (na4W 1))))) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3r (Band.height (k:=3006916) nu3t nu3u)) (Band.height (k:=3082916) nu3s (Band.height (k:=3146916) (na4X 1) (na4Y 1)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4Z 1) (Band.height (k:=3391916) (na40 1) (na41 1))) (Band.height (k:=3532916) (na42 1) (Band.height (k:=3610916) (na43 1) (na44 1)))))) (Band.line (x:=2530) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu36 (Band.height (k:=3006916) nu39 nu4a)) (Band.height (k:=3082916) nu37 (Band.height (k:=3146916) nu38 (na45 1)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na46 1) (Band.height (k:=3391916) (na47 1) (na48 1))) (Band.height (k:=3532916) (na49 1) (Band.height (k:=3610916) (na5a 1) (na5b 1))))) (Band.line (x:=3600) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) (na5c 1) (Band.height (k:=3006916) (na5j 1) (na5o 1))) (Band.height (k:=3082916) (na5d 1) (Band.height (k:=3146916) (na5e 1) (na5f 1)))) (Band.height (k:=3391916) (Band.height (k:=3257916) (na5g 1) (Band.height (k:=3322916) (na5h 1) (na5i 1))) (Band.height (k:=3532916) (Band.height (k:=3462916) (na5k 1) (na5l 1)) (Band.height (k:=3610916) (na5m 1) (na5n 1))))) (Band.height (k:=3297916) (Band.height (k:=3142916) (Band.height (k:=3052916) (na5p 1) (na5q 1)) (Band.height (k:=3220916) (na5r 1) (na5s 1))) (Band.height (k:=3473916) (Band.height (k:=3383916) (na5t 1) (na5u 1)) (Band.height (k:=3567916) (na5v 1) (Band.height (k:=3654916) (na5w 1) (na5x 1))))))))
 · exact(Band.line (x:=2100) (Band.line (x:=1820) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu2R (Band.height (k:=3006916) nu2T nu2U)) (Band.height (k:=3082916) nu2S (Band.height (k:=3146916) (na4P 2) (na4Q 2)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4R 2) (Band.height (k:=3391916) (na4S 2) (na4T 2))) (Band.height (k:=3532916) (na4U 2) (Band.height (k:=3610916) (na4V 2) (na4W 2))))) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3v (Band.height (k:=3006916) nu3x nu3y)) (Band.height (k:=3082916) nu3w (Band.height (k:=3146916) (na4X 2) (na4Y 2)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4Z 2) (Band.height (k:=3391916) (na40 2) (na41 2))) (Band.height (k:=3532916) (na42 2) (Band.height (k:=3610916) (na43 2) (na44 2)))))) (Band.line (x:=2530) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu4b (Band.height (k:=3006916) nu4e nu4f)) (Band.height (k:=3082916) nu4c (Band.height (k:=3146916) nu4d (na45 2)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na46 2) (Band.height (k:=3391916) (na47 2) (na48 2))) (Band.height (k:=3532916) (na49 2) (Band.height (k:=3610916) (na5a 2) (na5b 2))))) (Band.line (x:=3600) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) (na5c 2) (Band.height (k:=3006916) (na5j 2) (na5o 2))) (Band.height (k:=3082916) (na5d 2) (Band.height (k:=3146916) (na5e 2) (na5f 2)))) (Band.height (k:=3391916) (Band.height (k:=3257916) (na5g 2) (Band.height (k:=3322916) (na5h 2) (na5i 2))) (Band.height (k:=3532916) (Band.height (k:=3462916) (na5k 2) (na5l 2)) (Band.height (k:=3610916) (na5m 2) (na5n 2))))) (Band.height (k:=3297916) (Band.height (k:=3142916) (Band.height (k:=3052916) (na5p 2) (na5q 2)) (Band.height (k:=3220916) (na5r 2) (na5s 2))) (Band.height (k:=3473916) (Band.height (k:=3383916) (na5t 2) (na5u 2)) (Band.height (k:=3567916) (na5v 2) (Band.height (k:=3654916) (na5w 2) (na5x 2))))))))
 · exact(Band.line (x:=2100) (Band.line (x:=1820) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu2V (Band.height (k:=3006916) nu2X nu2Y)) (Band.height (k:=3082916) nu2W (Band.height (k:=3146916) (na4P 3) (na4Q 3)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4R 3) (Band.height (k:=3391916) (na4S 3) (na4T 3))) (Band.height (k:=3532916) (na4U 3) (Band.height (k:=3610916) (na4V 3) (na4W 3))))) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3z (Band.height (k:=3006916) nu3B nu3C)) (Band.height (k:=3082916) nu3A (Band.height (k:=3146916) (na4X 3) (na4Y 3)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4Z 3) (Band.height (k:=3391916) (na40 3) (na41 3))) (Band.height (k:=3532916) (na42 3) (Band.height (k:=3610916) (na43 3) (na44 3)))))) (Band.line (x:=2530) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu4g (Band.height (k:=3006916) nu4j nu4k)) (Band.height (k:=3082916) nu4h (Band.height (k:=3146916) nu4i (na45 3)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na46 3) (Band.height (k:=3391916) (na47 3) (na48 3))) (Band.height (k:=3532916) (na49 3) (Band.height (k:=3610916) (na5a 3) (na5b 3))))) (Band.line (x:=3600) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) (na5c 3) (Band.height (k:=3006916) (na5j 3) (na5o 3))) (Band.height (k:=3082916) (na5d 3) (Band.height (k:=3146916) (na5e 3) (na5f 3)))) (Band.height (k:=3391916) (Band.height (k:=3257916) (na5g 3) (Band.height (k:=3322916) (na5h 3) (na5i 3))) (Band.height (k:=3532916) (Band.height (k:=3462916) (na5k 3) (na5l 3)) (Band.height (k:=3610916) (na5m 3) (na5n 3))))) (Band.height (k:=3297916) (Band.height (k:=3142916) (Band.height (k:=3052916) (na5p 3) (na5q 3)) (Band.height (k:=3220916) (na5r 3) (na5s 3))) (Band.height (k:=3473916) (Band.height (k:=3383916) (na5t 3) (na5u 3)) (Band.height (k:=3567916) (na5v 3) (Band.height (k:=3654916) (na5w 3) (na5x 3))))))))
 · exact(Band.line (x:=2100) (Band.line (x:=1820) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu2Z (Band.height (k:=3006916) nu21 nu22)) (Band.height (k:=3082916) nu20 (Band.height (k:=3146916) (na4P 4) (na4Q 4)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4R 4) (Band.height (k:=3391916) (na4S 4) (na4T 4))) (Band.height (k:=3532916) (na4U 4) (Band.height (k:=3610916) (na4V 4) (na4W 4))))) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3D (Band.height (k:=3006916) nu3F nu3G)) (Band.height (k:=3082916) nu3E (Band.height (k:=3146916) (na4X 4) (na4Y 4)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4Z 4) (Band.height (k:=3391916) (na40 4) (na41 4))) (Band.height (k:=3532916) (na42 4) (Band.height (k:=3610916) (na43 4) (na44 4)))))) (Band.line (x:=2530) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu4l (Band.height (k:=3006916) nu4o nu4p)) (Band.height (k:=3082916) nu4m (Band.height (k:=3146916) nu4n (na45 4)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na46 4) (Band.height (k:=3391916) (na47 4) (na48 4))) (Band.height (k:=3532916) (na49 4) (Band.height (k:=3610916) (na5a 4) (na5b 4))))) (Band.line (x:=3600) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) (na5c 4) (Band.height (k:=3006916) (na5j 4) (na5o 4))) (Band.height (k:=3082916) (na5d 4) (Band.height (k:=3146916) (na5e 4) (na5f 4)))) (Band.height (k:=3391916) (Band.height (k:=3257916) (na5g 4) (Band.height (k:=3322916) (na5h 4) (na5i 4))) (Band.height (k:=3532916) (Band.height (k:=3462916) (na5k 4) (na5l 4)) (Band.height (k:=3610916) (na5m 4) (na5n 4))))) (Band.height (k:=3297916) (Band.height (k:=3142916) (Band.height (k:=3052916) (na5p 4) (na5q 4)) (Band.height (k:=3220916) (na5r 4) (na5s 4))) (Band.height (k:=3473916) (Band.height (k:=3383916) (na5t 4) (na5u 4)) (Band.height (k:=3567916) (na5v 4) (Band.height (k:=3654916) (na5w 4) (na5x 4))))))))
 · exact(Band.line (x:=2100) (Band.line (x:=1820) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu23 (Band.height (k:=3006916) nu25 nu26)) (Band.height (k:=3082916) nu24 (Band.height (k:=3146916) (na4P 5) (na4Q 5)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4R 5) (Band.height (k:=3391916) (na4S 5) (na4T 5))) (Band.height (k:=3532916) (na4U 5) (Band.height (k:=3610916) (na4V 5) (na4W 5))))) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3H (Band.height (k:=3006916) nu3J nu3K)) (Band.height (k:=3082916) nu3I (Band.height (k:=3146916) (na4X 5) (na4Y 5)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4Z 5) (Band.height (k:=3391916) (na40 5) (na41 5))) (Band.height (k:=3532916) (na42 5) (Band.height (k:=3610916) (na43 5) (na44 5)))))) (Band.line (x:=2530) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu4q (Band.height (k:=3006916) nu4t nu4u)) (Band.height (k:=3082916) nu4r (Band.height (k:=3146916) nu4s (na45 5)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na46 5) (Band.height (k:=3391916) (na47 5) (na48 5))) (Band.height (k:=3532916) (na49 5) (Band.height (k:=3610916) (na5a 5) (na5b 5))))) (Band.line (x:=3600) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) (na5c 5) (Band.height (k:=3006916) (na5j 5) (na5o 5))) (Band.height (k:=3082916) (na5d 5) (Band.height (k:=3146916) (na5e 5) (na5f 5)))) (Band.height (k:=3391916) (Band.height (k:=3257916) (na5g 5) (Band.height (k:=3322916) (na5h 5) (na5i 5))) (Band.height (k:=3532916) (Band.height (k:=3462916) (na5k 5) (na5l 5)) (Band.height (k:=3610916) (na5m 5) (na5n 5))))) (Band.height (k:=3297916) (Band.height (k:=3142916) (Band.height (k:=3052916) (na5p 5) (na5q 5)) (Band.height (k:=3220916) (na5r 5) (na5s 5))) (Band.height (k:=3473916) (Band.height (k:=3383916) (na5t 5) (na5u 5)) (Band.height (k:=3567916) (na5v 5) (Band.height (k:=3654916) (na5w 5) (na5x 5))))))))
 · exact(Band.line (x:=2100) (Band.line (x:=1820) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu27 (Band.height (k:=3006916) nu29 nu3a)) (Band.height (k:=3082916) nu28 (Band.height (k:=3146916) (na4P 6) (na4Q 6)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4R 6) (Band.height (k:=3391916) (na4S 6) (na4T 6))) (Band.height (k:=3532916) (na4U 6) (Band.height (k:=3610916) (na4V 6) (na4W 6))))) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3L (Band.height (k:=3006916) nu3N nu3O)) (Band.height (k:=3082916) nu3M (Band.height (k:=3146916) (na4X 6) (na4Y 6)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4Z 6) (Band.height (k:=3391916) (na40 6) (na41 6))) (Band.height (k:=3532916) (na42 6) (Band.height (k:=3610916) (na43 6) (na44 6)))))) (Band.line (x:=2530) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu4v (Band.height (k:=3006916) nu4y nu4z)) (Band.height (k:=3082916) nu4w (Band.height (k:=3146916) nu4x (na45 6)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na46 6) (Band.height (k:=3391916) (na47 6) (na48 6))) (Band.height (k:=3532916) (na49 6) (Band.height (k:=3610916) (na5a 6) (na5b 6))))) (Band.line (x:=3600) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) (na5c 6) (Band.height (k:=3006916) (na5j 6) (na5o 6))) (Band.height (k:=3082916) (na5d 6) (Band.height (k:=3146916) (na5e 6) (na5f 6)))) (Band.height (k:=3391916) (Band.height (k:=3257916) (na5g 6) (Band.height (k:=3322916) (na5h 6) (na5i 6))) (Band.height (k:=3532916) (Band.height (k:=3462916) (na5k 6) (na5l 6)) (Band.height (k:=3610916) (na5m 6) (na5n 6))))) (Band.height (k:=3297916) (Band.height (k:=3142916) (Band.height (k:=3052916) (na5p 6) (na5q 6)) (Band.height (k:=3220916) (na5r 6) (na5s 6))) (Band.height (k:=3473916) (Band.height (k:=3383916) (na5t 6) (na5u 6)) (Band.height (k:=3567916) (na5v 6) (Band.height (k:=3654916) (na5w 6) (na5x 6))))))))
 · exact(Band.line (x:=2100) (Band.line (x:=1820) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3b (Band.height (k:=3006916) nu3d nu3e)) (Band.height (k:=3082916) nu3c (Band.height (k:=3146916) (na4P 7) (na4Q 7)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4R 7) (Band.height (k:=3391916) (na4S 7) (na4T 7))) (Band.height (k:=3532916) (na4U 7) (Band.height (k:=3610916) (na4V 7) (na4W 7))))) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3P (Band.height (k:=3006916) nu3R nu3S)) (Band.height (k:=3082916) nu3Q (Band.height (k:=3146916) (na4X 7) (na4Y 7)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4Z 7) (Band.height (k:=3391916) (na40 7) (na41 7))) (Band.height (k:=3532916) (na42 7) (Band.height (k:=3610916) (na43 7) (na44 7)))))) (Band.line (x:=2530) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu4A (Band.height (k:=3006916) nu4D nu4E)) (Band.height (k:=3082916) nu4B (Band.height (k:=3146916) nu4C (na45 7)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na46 7) (Band.height (k:=3391916) (na47 7) (na48 7))) (Band.height (k:=3532916) (na49 7) (Band.height (k:=3610916) (na5a 7) (na5b 7))))) (Band.line (x:=3600) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) (na5c 7) (Band.height (k:=3006916) (na5j 7) (na5o 7))) (Band.height (k:=3082916) (na5d 7) (Band.height (k:=3146916) (na5e 7) (na5f 7)))) (Band.height (k:=3391916) (Band.height (k:=3257916) (na5g 7) (Band.height (k:=3322916) (na5h 7) (na5i 7))) (Band.height (k:=3532916) (Band.height (k:=3462916) (na5k 7) (na5l 7)) (Band.height (k:=3610916) (na5m 7) (na5n 7))))) (Band.height (k:=3297916) (Band.height (k:=3142916) (Band.height (k:=3052916) (na5p 7) (na5q 7)) (Band.height (k:=3220916) (na5r 7) (na5s 7))) (Band.height (k:=3473916) (Band.height (k:=3383916) (na5t 7) (na5u 7)) (Band.height (k:=3567916) (na5v 7) (Band.height (k:=3654916) (na5w 7) (na5x 7))))))))
 · exact(Band.line (x:=2100) (Band.line (x:=1820) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3f (Band.height (k:=3006916) nu3h nu3i)) (Band.height (k:=3082916) nu3g (Band.height (k:=3146916) (na4P 8) (na4Q 8)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4R 8) (Band.height (k:=3391916) (na4S 8) (na4T 8))) (Band.height (k:=3532916) (na4U 8) (Band.height (k:=3610916) (na4V 8) (na4W 8))))) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3T (Band.height (k:=3006916) nu3V nu3W)) (Band.height (k:=3082916) nu3U (Band.height (k:=3146916) (na4X 8) (na4Y 8)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4Z 8) (Band.height (k:=3391916) (na40 8) (na41 8))) (Band.height (k:=3532916) (na42 8) (Band.height (k:=3610916) (na43 8) (na44 8)))))) (Band.line (x:=2530) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu4F (Band.height (k:=3006916) nu4I nu4J)) (Band.height (k:=3082916) nu4G (Band.height (k:=3146916) nu4H (na45 8)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na46 8) (Band.height (k:=3391916) (na47 8) (na48 8))) (Band.height (k:=3532916) (na49 8) (Band.height (k:=3610916) (na5a 8) (na5b 8))))) (Band.line (x:=3600) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) (na5c 8) (Band.height (k:=3006916) (na5j 8) (na5o 8))) (Band.height (k:=3082916) (na5d 8) (Band.height (k:=3146916) (na5e 8) (na5f 8)))) (Band.height (k:=3391916) (Band.height (k:=3257916) (na5g 8) (Band.height (k:=3322916) (na5h 8) (na5i 8))) (Band.height (k:=3532916) (Band.height (k:=3462916) (na5k 8) (na5l 8)) (Band.height (k:=3610916) (na5m 8) (na5n 8))))) (Band.height (k:=3297916) (Band.height (k:=3142916) (Band.height (k:=3052916) (na5p 8) (na5q 8)) (Band.height (k:=3220916) (na5r 8) (na5s 8))) (Band.height (k:=3473916) (Band.height (k:=3383916) (na5t 8) (na5u 8)) (Band.height (k:=3567916) (na5v 8) (Band.height (k:=3654916) (na5w 8) (na5x 8))))))))
 · exact(Band.line (x:=2100) (Band.line (x:=1820) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3j (Band.height (k:=3006916) nu3l nu3m)) (Band.height (k:=3082916) nu3k (Band.height (k:=3146916) (na4P 9) (na4Q 9)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4R 9) (Band.height (k:=3391916) (na4S 9) (na4T 9))) (Band.height (k:=3532916) (na4U 9) (Band.height (k:=3610916) (na4V 9) (na4W 9))))) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu3X (Band.height (k:=3006916) nu3Z nu30)) (Band.height (k:=3082916) nu3Y (Band.height (k:=3146916) (na4X 9) (na4Y 9)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na4Z 9) (Band.height (k:=3391916) (na40 9) (na41 9))) (Band.height (k:=3532916) (na42 9) (Band.height (k:=3610916) (na43 9) (na44 9)))))) (Band.line (x:=2530) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) nu4K (Band.height (k:=3006916) nu4N nu4O)) (Band.height (k:=3082916) nu4L (Band.height (k:=3146916) nu4M (na45 9)))) (Band.height (k:=3462916) (Band.height (k:=3257916) (na46 9) (Band.height (k:=3391916) (na47 9) (na48 9))) (Band.height (k:=3532916) (na49 9) (Band.height (k:=3610916) (na5a 9) (na5b 9))))) (Band.line (x:=3600) (Band.height (k:=3197916) (Band.height (k:=3044916) (Band.height (k:=2952916) (na5c 9) (Band.height (k:=3006916) (na5j 9) (na5o 9))) (Band.height (k:=3082916) (na5d 9) (Band.height (k:=3146916) (na5e 9) (na5f 9)))) (Band.height (k:=3391916) (Band.height (k:=3257916) (na5g 9) (Band.height (k:=3322916) (na5h 9) (na5i 9))) (Band.height (k:=3532916) (Band.height (k:=3462916) (na5k 9) (na5l 9)) (Band.height (k:=3610916) (na5m 9) (na5n 9))))) (Band.height (k:=3297916) (Band.height (k:=3142916) (Band.height (k:=3052916) (na5p 9) (na5q 9)) (Band.height (k:=3220916) (na5r 9) (na5s 9))) (Band.height (k:=3473916) (Band.height (k:=3383916) (na5t 9) (na5u 9)) (Band.height (k:=3567916) (na5v 9) (Band.height (k:=3654916) (na5w 9) (na5x 9))))))))
theorem nl7N:ResidualFrom 3 22 9 85841 3685415:=
 RidgePass19.Item.discharge (dep:=4) (conclude (b:=22) (u:=9) (j:=3685415) (q:=85841) (dep:=4) (by decide) (by decide) (by decide) no4p) (by decide)
end Aster71.Contact.GablePass19
end
end
