import ProximityPrize.SubmissionLower.QuadTangent
import ProximityPrize.SubmissionLower.QuadClear
import ProximityPrize.SubmissionLower.QuadLift
import Mathlib.Algebra.Polynomial.RingDivision
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial Aster71.Plane.QuadTaylor
open scoped nonZeroDivisors
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
def Vertical(G:B E):Prop:=
 ∃(D:Derivation ℤ (A E) (A E)) (e u v:A E),e≠0∧degreeOf 1 e≤1 ∧
  degreeOf 2 e=0 ∧
  let J:=tip D (headP G) (headQ G)
  e*J^2+headQ G*J*u+(headQ G)^3*v=0

def Layered(Q:Form k):Prop:=
 ∃(m:ℕ) (R B:Form k),Q=R^m*B∧degreeOf 2 B=0 ∧
  degreeOf 2 R≤1∧degreeOf 3 R=0

theorem time_prime(α:k):Prime ((X 0-C α):Form k):=by
 apply(MulEquiv.prime_iff (finSuccEquiv k 3)).mp
 rw[map_sub,finSuccEquiv_X_zero,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply]
 exact Polynomial.prime_X_sub_C _

theorem Layered.shrink{Q:Form k}{α:k}(h:Layered ((X 0-C α)*Q))
  (hq:Q≠0):Layered Q:=by
 obtain⟨m,R,B,h,hB,hR,hR'⟩:=h
 have hp:=time_prime α
 have hdiv:=hp.dvd_mul.mp (show X 0-C α∣R^m*B from ⟨Q,h.symm⟩)
 rcases hdiv with hr|hb
 · cases m with
   | zero=>exact(hp.not_dvd_one (by simpa using hr)).elim
   | succ m=>
    obtain⟨r,hr'⟩:=hp.dvd_of_dvd_pow hr
    have hz:r≠0:=by
     intro hr₀
     rw[hr',hr₀,mul_zero,zero_pow (by omega),zero_mul] at h
     exact mul_ne_zero hp.ne_zero hq h
    rw[hr',degreeOf_mul_eq hp.ne_zero hz] at hR hR'
    refine⟨m+1,r,(X 0-C α)^m*B,?_,?_,by omega,by omega⟩
    · apply mul_left_cancel₀ hp.ne_zero
      rw[h,hr',mul_pow,pow_succ (X 0-C α)]
      ring
    · apply Nat.eq_zero_of_le_zero
      have hdeg:degreeOf 2 ((X 0-C α):Form k)≤0:=by
       refine(degreeOf_sub_le ..).trans ?_
       simp[degreeOf_X_of_ne,show(2:Fin 4)≠0 by decide]
      exact(degreeOf_mul_le ..).trans (by
       rw[hB,add_zero];exact(degreeOf_pow_le ..).trans (by simp[Nat.eq_zero_of_le_zero hdeg]))
 · obtain⟨b,hb'⟩:=hb
   have hz:b≠0:=by
    intro hb₀
    rw[hb',hb₀,mul_zero,mul_zero] at h
    exact mul_ne_zero hp.ne_zero hq h
   rw[hb',mul_left_comm] at h
   rw[hb',degreeOf_mul_eq hp.ne_zero hz] at hB
   exact⟨m,R,b,mul_left_cancel₀ hp.ne_zero h,by omega,hR,hR'⟩

variable{a w l:ℕ}



theorem solve_heads(G:B E)(hd:level (some 2) G=1)
  (hy:level (some 0) G≤a)(hv:level (some 1) G≤w)
  (ht:G.natDegree≤l):
    
   (∀R∈({headP G,headQ G}:Set (A E)),degreeOf 0 R≤a∧degreeOf 1 R≤w∧degreeOf 2 R≤l) ∧
   ∀y v u s:E,(G.map (eval ![y,v,u])).eval s=0 →
    eval ![y,v,s] (headQ G)*u=eval ![y,v,s] (headP G):=by
 let F:=(finSuccEquiv E 3) (frontV G)
 have hf:F.natDegree=1:=by
  rw[←level_frontV G (some 2)] at hd
  exact(natDegree_finSuccEquiv (frontV G)).trans hd
 have hl (j:ℕ):degreeOf 0 (F.coeff j)≤a∧degreeOf 1 (F.coeff j)≤w ∧
   degreeOf 2 (F.coeff j)≤l:=by
  refine⟨(degreeOf_coeff_finSuccEquiv _ (0:Fin 3) _).trans ?_,
   (degreeOf_coeff_finSuccEquiv _ (1:Fin 3) _).trans ?_,
   (degreeOf_coeff_finSuccEquiv _ (2:Fin 3) _).trans ?_⟩
  · exact(level_frontV G (some 0)).trans_le hy
  · exact(level_frontV G (some 1)).trans_le hv
  · exact(level_frontV G none).trans_le ((level_none G).trans_le ht)
 unfold headP headQ
 change (∀R∈({- F.coeff 0,F.coeff 1}: Set (A E)),_)∧ ∀y v u s:E,_→eval ![y,v,s] (F.coeff 1)*u=eval ![y,v,s] (-F.coeff 0)
 constructor
 · intro R hR
   rcases hR with rfl|hR
   · simpa only[degreeOf_neg] using hl 0
   · exact(show R=F.coeff 1 from hR) ▸ hl 1
 intro y v u s hz
 have he:(F.map (eval ![y,v,s])).eval u=0:=by
  rw[show F=_ from rfl, ←eval_eq_eval_mv_eval',frontV,eval_rename]
  have he:(Fin.cons u ![y,v,s]:Fin 4→E) ∘ perm =
    (fun o=>Option.elim o s ![y,v,u]):=by
   funext o
   cases o with
   | none=>rfl
   | some j=>fin_cases j<;>rfl
  rw[he,optionEquivLeft_elim_eval,AlgEquiv.apply_symm_apply,hz]
 rw[Polynomial.eval_map,Polynomial.eval₂_eq_sum_range' _ (p:=F) (n:=2) (by omega),
  Finset.sum_range_succ,Finset.sum_range_one,pow_zero,pow_one,mul_one] at he
 rw[map_neg]
 exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans he)


theorem clear_layers(P Q R B:A E)(m:ℕ)(hQ:Q=R^m*B)
  (hB:degreeOf 1 B=0)(hR:degreeOf 1 R≤1)(hR':degreeOf 2 R=0):
  ∃S T:Aux k, ∃r:Polynomial k,r≠0 ∧
   P*C (ν r)=map ν S∧Q*C (ν r)=map ν T∧Layered (lower T):=by
 obtain⟨A₀,_,s,hs,hA,_⟩:=clear_pair (k:=k) P P
 obtain⟨R₀,B₀,t,ht,hR₀,hB₀⟩:=clear_pair (k:=k) R B
 refine⟨A₀*C (t^(m+1)),R₀^m*(B₀*C s),s*t^(m+1),
  mul_ne_zero hs (pow_ne_zero _ ht),?_,?_,?_⟩
 · rw[map_mul,map_mul,map_mul,map_C,←hA,mul_assoc]
 · simp only[hQ,map_mul,map_pow,map_C,←hR₀,←hB₀,mul_pow,pow_succ]
   ring
 · rw[map_mul,map_pow,map_mul]
   refine⟨m,lower R₀,lower B₀*lower (C s),rfl,?_,(degree_clear hR₀ 1).trans hR,
    Nat.eq_zero_of_le_zero ((degree_clear hR₀ 2).trans hR'.le)⟩
   rw[lower_C]
   exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans
    (Nat.add_le_add ((degree_clear hB₀ 1).trans hB.le) (deg_time 1 s)))


end Aster71.Plane.Quad
end
