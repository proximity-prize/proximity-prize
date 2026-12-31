import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finsupp.Fintype
import ProximityPrize.SubmissionLower.TrialChoice
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Data.Finsupp.Weight
import ProximityPrize.SubmissionLower.FrobeniusTerms
import ProximityPrize.SubmissionLower.FrobCollision
import ProximityPrize.SubmissionLower.Arc117
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial Finset Module
open scoped Classical
local notation "Pol" => MvPolynomial (Fin 4)
def lex4:MonomialOrder (Fin 4):=MonomialOrder.lex
variable{E:Type} [Field E]{m:ℕ}

def pivots(W:Submodule E (Pol E))(S:Finset (Fin 4 →₀ ℕ)):=
 S.filter (fun e=> ∃F∈W,F≠0∧lex4.degree F=e)

theorem pivot_lower(W:Submodule E (Pol E))(S:Finset (Fin 4 →₀ ℕ))
  (hs:∀F∈W,F.support⊆S):finrank E W≤(pivots W S).card:=by
 let f:W →ₗ[E] (↥(pivots W S)→E):=
  LinearMap.pi fun e=>(lcoeff (R:=E) e.val).domRestrict W
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero f).mpr
  intro F hf
  by_contra hne
  have hF:F.val≠0:=fun h=>hne (Subtype.ext h)
  have he:lex4.degree F.val∈pivots W S:=
   mem_filter.mpr ⟨hs _ F.property (lex4.degree_mem_support hF),F.val,F.property,hF,rfl⟩
  exact(lex4.coeff_degree_ne_zero_iff.mpr hF) (congrFun hf ⟨_,he⟩)
 have h:=LinearMap.finrank_le_finrank_of_injective hf
 rwa[Module.finrank_pi,Fintype.card_coe] at h

def pack(e:Fin 4 →₀ ℕ)(r:Fin 4→Fin m):Fin 4 →₀ ℕ:=
 m•e+Finsupp.equivFunOnFinite.symm (fun i=>(r i).val)

theorem pack_apply(e:Fin 4 →₀ ℕ)(r:Fin 4→Fin m)(i:Fin 4):
  pack e r i=m*e i+(r i).val:=by
 simp[pack,Finsupp.smul_apply,smul_eq_mul]

theorem pack_inj(hm:0< m){a b:Fin 4 →₀ ℕ}{r s:Fin 4→Fin m}
  (h:pack a r=pack b s):a=b∧r=s:=by
 have hj (i:Fin 4):m*a i+(r i).val=m*b i+(s i).val:=by
  simpa only[pack_apply] using DFunLike.congr_fun h i
 have hs (i:Fin 4):(r i).val=(s i).val:=by
  have h':=congrArg (fun x=>x%m) (hj i)
  simpa only[Nat.add_mod,Nat.mul_mod_right,zero_add,
   Nat.mod_eq_of_lt (r i).isLt,Nat.mod_eq_of_lt (s i).isLt] using h'
 refine⟨Finsupp.ext (fun i=> ?_),funext (fun i=>Fin.ext (hs i))⟩
 have h':=hj i
 rw[hs i] at h'
 exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h')

theorem separate{ι:Type} [Fintype ι](F:ι→ Pol E)
  (hn:∀i,F i≠0)(hd:Function.Injective (fun i=>lex4.degree (F i)))
  (c:ι→E)(hc: ∑i,c i•F i=0):c=0:=by
 funext j
 by_contra hj
 let S:=univ.filter (fun i=>c i≠0)
 obtain⟨i,hi,he⟩:=exists_max_image S (fun i=>lex4.toSyn (lex4.degree (F i)))
  ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
 have hx:(∑i,c i•F i).coeff (lex4.degree (F i))=0:=by simp[hc]
 rw[coeff_sum,sum_eq_single i] at hx
 · rw[coeff_smul,smul_eq_mul] at hx
   exact(mul_ne_zero (mem_filter.mp hi).2 (lex4.coeff_degree_ne_zero_iff.mpr (hn i))) hx
 · intro k _ hk
   rw[coeff_smul,smul_eq_mul]
   by_cases hck:c k=0
   · rw[hck,zero_mul]
   rw[mul_eq_zero]
   right
   by_contra hki
   have he':=he k (mem_filter.mpr ⟨mem_univ _,hck⟩)
   have hle:=lex4.degree_le_iff.mp (le_refl (lex4.toSyn (lex4.degree (F k))))
    _ (MvPolynomial.mem_support_iff.mpr hki)
   exact hk (hd (lex4.toSyn.injective (le_antisymm he' hle)))
 exact fun h'=>False.elim (h' (mem_univ _))


theorem pivot_transfer(hm:0< m)(W:Submodule E (Pol E))(S J:Finset (Fin 4 →₀ ℕ))
  (hs:∀F∈W,F.support⊆S)
  (L:Submodule E (Pol E))
  (hmul:∀F∈W, ∀r:Fin 4→Fin m,
   F^m*monomial (Finsupp.equivFunOnFinite.symm (fun i=>(r i).val)) (1:E)∈L)
  (hj:∀F∈L,F≠0→ ∃e∈J,F.coeff e≠0):
  finrank E W*m^4≤J.card:=by
 let I:=pivots W S
 have hu (i: ↥I):∃F∈W,F≠0∧lex4.degree F=i.val:=(mem_filter.mp i.property).2
 choose F hF hn hd using hu
 let jset:= ↥I×(Fin 4→Fin m)
 let U:jset→ Pol E:=fun p=>
  F p.1^m*monomial (Finsupp.equivFunOnFinite.symm (fun i=>(p.2 i).val)) (1:E)
 have hn' (p:jset):U p≠0:=
  mul_ne_zero (pow_ne_zero _ (hn _)) (monomial_eq_zero.not.mpr one_ne_zero)
 have hp (p:jset):lex4.degree (U p)=pack p.1.val p.2:=by
  unfold U pack
  rw[lex4.degree_mul (pow_ne_zero _ (hn p.1)) (monomial_eq_zero.not.mpr one_ne_zero),
   lex4.degree_pow,hd,lex4.degree_monomial,if_neg one_ne_zero]
 have hi:Function.Injective (fun i=>lex4.degree (U i)):=by
  intro i j h
  obtain⟨he,hr⟩:=pack_inj hm ((hp i).symm.trans (h.trans (hp j)))
  exact Prod.ext (Subtype.ext he) hr
 let f:(jset→E) →ₗ[E] Pol E:= ∑i,(LinearMap.proj i).smulRight (U i)
 have he (c:jset→E):f c= ∑i,c i•U i:=by
  simp[f,LinearMap.sum_apply]
 let g:(jset→E) →ₗ[E] (↥J→E):=
  LinearMap.pi fun e=>(lcoeff (R:=E) e.val).comp f
 have hg:Function.Injective g:=by
  apply(injective_iff_map_eq_zero g).mpr
  intro c hc
  apply separate U hn' hi
  rw[←he]
  have hmem:f c∈L:=by
   rw[he]
   exact Submodule.sum_mem L fun i _=>L.smul_mem _ (hmul _ (hF i.1) i.2)
  by_contra hne
  obtain⟨e,he',hen⟩:=hj _ hmem hne
  exact hen (congrFun hc ⟨e,he'⟩)
 have h:=LinearMap.finrank_le_finrank_of_injective hg
 rw[Module.finrank_pi,Module.finrank_pi,Fintype.card_coe] at h
 simp only[jset,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
 exact(Nat.mul_le_mul_right _ (pivot_lower W S hs)).trans h

end Aster71.Layers.Frob
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial Finset Census
open scoped Classical
variable{E:Type} [Field E]{a w m:ℕ}{F:MvPolynomial (Fin 4) E}
def gridBox(a w:ℕ):Finset (Fin 4 →₀ ℕ):=
 (flat.region a w).toFinset

theorem gridBox_mem{e:Fin 4 →₀ ℕ}:
  e∈gridBox a w↔e.degree≤a∧Finsupp.weight Fin.val e≤w:=by
 rw[gridBox,Set.mem_toFinset,Box.region,Set.mem_ofPred_eq,
  flat_standard.first,flat_standard.second,←Finsupp.degree_eq_weight_one]

theorem gridBox_frame:F∈flat.frame E a w↔F.support⊆gridBox a w:=by
 rw[Box.frame,mem_restrictSupport_iff,gridBox]
 exact⟨fun hs _ he=>Set.mem_toFinset.mpr (hs he),
  fun hs _ he=>Set.mem_toFinset.mp (hs he)⟩

theorem gridBox_count:(gridBox 144504 63006).card=803480617171045050:=by
 rw[gridBox,Set.toFinset_card]
 change flat.count 144504 63006=_
 have h:=Tests.debitI_eq 144504 63006 0 0
 have h':amt (Tests.debitI 144504 63006 0 0) =
   864*803480617171045050:=by decide+kernel
 rw[h',Layers.debit,if_pos (by decide),Nat.sub_zero,Nat.sub_zero] at h
 omega

private theorem frame_power(hf:F∈flat.frame E a w)(n:ℕ):
  F^n∈flat.frame E (a*n) (w*n):=by
 induction n with
 | zero=>rw[pow_zero,mul_zero,mul_zero];exact flat.one_frame E 0 0
 | succ n ih=>
  rw[pow_succ,Nat.mul_succ,Nat.mul_succ]
  exact flat.frame_mul ih hf

theorem gridBox_pack(hf:F∈flat.frame E a w)(r:Fin 4→Fin m):
  (F^m*monomial (Finsupp.equivFunOnFinite.symm (fun i=>(r i).val)) (1:E)).support ⊆
  gridBox ((a+4)*m) ((w+6)*m):=by
 let d:=Finsupp.equivFunOnFinite.symm (fun i=>(r i).val)
 have hr:monomial d (1:E)∈flat.frame E (4*m) (6*m):=by
  rw[gridBox_frame,support_monomial,if_neg one_ne_zero,singleton_subset_iff,gridBox_mem,
   Contact.deg_eq]
  have hw:Finsupp.weight Fin.val d=d 1+2*d 2+3*d 3:=Contact.ord_eq d
  rw[hw]
  have he (i:Fin 4):d i< m:=(r i).isLt
  have h₀:=he 0
  have h₁:=he 1
  have h₂:=he 2
  have h₃:=he 3
  omega
 rw[←gridBox_frame,add_mul,add_mul]
 exact flat.frame_mul (frame_power hf m) hr


end Aster71.Layers.Frob
end
end
section
set_option autoImplicit false
namespace Aster71.Layers.Frob
set_option Elab.async false
open Finset
open scoped BigOperators
private abbrev Cube(n p:ℕ):=Fin n→Fin p

private theorem sum_cons{n p:ℕ}(f:Cube (n+1) p→ℕ):
  (∑x,f x)= ∑a:Fin p, ∑x:Cube n p,f (Fin.cons a x):=by
 rw[←Fintype.sum_prod_type' (fun a (x:Cube n p)=>f (Fin.cons a x))]
 exact(Fintype.sum_equiv (Fin.consEquiv fun _:Fin (n+1)=>Fin p)
  (fun mx:Fin p×Cube n p=>f (Fin.cons mx.1 mx.2)) f (fun _=>rfl)).symm

/-- Chebyshev's inequality applied successively to each coordinate of the uniform product. -/
private theorem product_mean{p:ℕ}(n:ℕ)(f g:Cube n p→ℕ)
  (hf:Antitone f)(hg:Monotone g):
  p^n*(∑x,f x*g x)≤(∑x,f x) * ∑x,g x:=by
 induction n with
 | zero=>
  let _:Unique (Cube 0 p):=⟨⟨Fin.elim0⟩,fun x=>funext fun i=>Fin.elim0 i⟩
  simp
 | succ n ih=>
  let F (a:Fin p):= ∑x:Cube n p,f (Fin.cons a x)
  let G (a:Fin p):= ∑x:Cube n p,g (Fin.cons a x)
  let H (a:Fin p):= ∑x:Cube n p,f (Fin.cons a x)*g (Fin.cons a x)
  have hF:Antitone F:=fun _ _ hab=>
   sum_le_sum fun _ _=>hf (Fin.cons_le_cons.mpr ⟨hab,le_rfl⟩)
  have hG:Monotone G:=fun _ _ hab=>
   sum_le_sum fun _ _=>hg (Fin.cons_le_cons.mpr ⟨hab,le_rfl⟩)
  have hlocal (a:Fin p):p^n*H a≤F a*G a:=
   ih _ _ (fun _ _ h=>hf (Fin.cons_le_cons.mpr ⟨le_rfl,h⟩))
    (fun _ _ h=>hg (Fin.cons_le_cons.mpr ⟨le_rfl,h⟩))
  have hs:p^n*(∑a,H a)≤ ∑a,F a*G a:=by
   rw[mul_sum]
   exact sum_le_sum fun a _=>hlocal a
  have hc:=(hF.antivary hG).card_mul_sum_le_sum_mul_sum
  rw[Fintype.card_fin] at hc
  rw[sum_cons (fun x=>f x*g x),sum_cons f,sum_cons g]
  change p^(n+1)*(∑a,H a)≤(∑a,F a)*(∑a,G a)
  rw[pow_succ,mul_comm (p^n) p,mul_assoc]
  exact(Nat.mul_le_mul_left _ hs).trans hc

private noncomputable def extension{p:ℕ}(R:Finset (Cube 4 p))
  (v:Cube 4 p→ℕ)(x:Cube 4 p):ℕ:=by
 classical
 exact(R.filter (· ≤ x)).sup v

/-- The sum on a downward-closed residue set is bounded by the complementary pair budget. -/
theorem mean{p fee:ℕ}(hp:0<p)(R:Finset (Fin 4→Fin p))
  (hR:∀i j,i≤j→j∈R→i∈R)(v:(Fin 4→Fin p)→ℕ)
  (hv:∀r∈R, ∀s∈R,(∀i,(r i).val+(s i).val<p)→v r+v s≤2*(fee)):
  ∑r∈R,v r≤R.card*(fee):=by
 classical
 rcases R.eq_empty_or_nonempty with hnil | hne
 · simp[hnil]
 let M:=extension R v
 let I (x:Cube 4 p):ℕ:=if x∈R then 1 else 0
 let rev (x:Cube 4 p):Cube 4 p:=fun i=>(x i).rev
 have hmono:Monotone M:=by
  intro x y hxy
  apply Finset.sup_mono
  intro z hz
  obtain⟨hzR,hzx⟩:=mem_filter.mp hz
  exact mem_filter.mpr ⟨hzR,hzx.trans hxy⟩
 have hanti:Antitone I:=by
  intro x y hxy
  by_cases hy:y∈R
  · simp[I,hy,hR _ _ hxy hy]
  · simp[I,hy]
 have hne' (x:Cube 4 p):(R.filter (· ≤ x)).Nonempty:=by
  let z:Cube 4 p:=fun _=>⟨0,hp⟩
  have hz (y:Cube 4 p):z≤y:=fun _=>Nat.zero_le _
  obtain⟨r,hr⟩:=hne
  exact⟨z,mem_filter.mpr ⟨hR z r (hz r) hr,hz x⟩⟩
 have hb (x:Cube 4 p):M x+M (rev x)≤2*(fee):=by
  obtain⟨r,hr,her⟩:=exists_mem_eq_sup _ (hne' x) v
  obtain⟨s,hs,hes⟩:=exists_mem_eq_sup _ (hne' (rev x)) v
  have hr₀:=mem_filter.mp hr
  have hs₀:=mem_filter.mp hs
  change (R.filter (· ≤ x)).sup v+(R.filter (· ≤ rev x)).sup v≤_
  rw[her,hes]
  refine hv r hr₀.1 s hs₀.1 fun i=> ?_
  have hri:(r i).val≤(x i).val:=hr₀.2 i
  have hsi:(s i).val≤((x i).rev).val:=hs₀.2 i
  rw[Fin.val_rev] at hsi
  exact(show(r i).val+(s i).val<p by have:=(x i).isLt;omega)
 have hrev:Function.Involutive rev:=fun x=>funext fun i=>by simp[rev]
 have hsum_rev:(∑x,M (rev x))= ∑x,M x:=
  Fintype.sum_equiv hrev.toPerm (fun x=>M (rev x)) M (fun _=>rfl)
 have hall:(∑x,M x)≤p^4*(fee):=by
  have hs:(∑x,(M x+M (rev x)))≤ ∑_x:Cube 4 p,2*(fee):=
   sum_le_sum fun x _=>hb x
  rw[sum_add_distrib,hsum_rev] at hs
  simp only[sum_const,card_univ,smul_eq_mul,Fintype.card_pi_const,Fintype.card_fin] at hs
  rw[show p^4*(2*(fee))=2*(p^4*(fee)) by ring] at hs
  omega
 have hI:(∑x,I x)=R.card:=by
  simp[I]
 have hIM:(∑x,I x*M x)= ∑x∈R,M x:=by
  have h (x):I x*M x=if x∈R then M x else 0:=by
   by_cases hx:x∈R<;>simp[I,hx]
  simp[h]
 have hmean:=product_mean 4 I M hanti hmono
 rw[hIM,hI] at hmean
 apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 4)
 calc
  p^4*(∑r∈R,v r)≤p^4 * ∑r∈R,M r:=
   Nat.mul_le_mul_left _ (sum_le_sum fun r hr=>le_sup (f:=v) (mem_filter.mpr ⟨hr,le_rfl⟩))
  _≤R.card * ∑r,M r:=hmean
  _≤R.card*(p^4*(fee)):=Nat.mul_le_mul_left _ hall
  _=p^4*(R.card*(fee)):=by ring

end Aster71.Layers.Frob
noncomputable section
namespace Aster71.Layers.Frob
section
set_option Elab.async false
section
open Finset
set_option maxHeartbeats 800000
/-- Group exponents by their coordinatewise quotients. Each group gives
    a downward-closed subset of the residue cube. -/
theorem slice{p fee:ℕ}(hp:0<p)(S:Finset (Fin 4 →₀ ℕ))
  (hS:∀i j,i≤j→j∈S→i∈S)(v:(Fin 4 →₀ ℕ)→ℕ)
  (hv:∀r∈S, ∀s∈S,(∀i,r i%p+s i%p<p)→v r+v s≤2*(fee)):
  ∑r∈S,v r≤S.card*(fee):=by
 classical
 let quot (e:Fin 4 →₀ ℕ) (i:Fin 4):=e i/p
 have ht:∀e∈S,quot e∈S.image quot:=fun _ he=>mem_image_of_mem quot he
 have hb:(∑e∈S,(fee))=S.card*(fee):=sum_const_nat fun _ _=>rfl
 rw[←hb,←sum_fiberwise_of_maps_to ht,←sum_fiberwise_of_maps_to ht (fun _=>fee)]
 apply sum_le_sum
 intro d _
 let join (r:Fin 4→Fin p):=Finsupp.equivFunOnFinite.symm
  (fun i=>p*d i+(r i).val)
 have hj (r:Fin 4→Fin p) (i):join r i=p*d i+(r i).val:=by simp[join]
 have hm (r:Fin 4→Fin p) (i):join r i%p=(r i).val:=by
  rw[hj,Nat.mul_add_mod,Nat.mod_eq_of_lt (r i).isLt]
 have hq (r:Fin 4→Fin p):quot (join r)=d:=by
  funext i
  change join r i/p=d i
  rw[hj,Nat.mul_add_div hp,Nat.div_eq_of_lt (r i).isLt,add_zero]
 have hi:Function.Injective join:=by
  intro r s he
  funext i
  apply Fin.ext
  rw[←hm,←hm,he]
 let R:=univ.filter (fun r=>join r∈S)
 have heq:S.filter (fun e=>quot e=d)=R.image join:=by
  ext e
  rw[mem_filter,mem_image]
  constructor
  · rintro ⟨he,hed⟩
    let r (i:Fin 4):Fin p:=⟨e i%p,Nat.mod_lt _ hp⟩
    have hje:join r=e:=by
     ext i
     rw[hj,←congrFun hed i]
     exact Nat.div_add_mod (e i) p
    exact⟨r,mem_filter.mpr ⟨mem_univ _,by rwa[hje]⟩,hje⟩
  · rintro ⟨r,hr,rfl⟩
    exact⟨(mem_filter.mp hr).2,hq r⟩
 rw[heq,sum_image hi.injOn,sum_image hi.injOn,sum_const_nat (fun _ _=>rfl)]
 refine mean (fee:=fee) hp R ?_ (fun r=>v (join r)) ?_
 · intro r s h hs
   apply mem_filter.mpr
   refine⟨mem_univ _,hS _ _ ?_ (mem_filter.mp hs).2⟩
   intro i
   rw[hj,hj]
   exact Nat.add_le_add_left (h i) _
 · intro r hr s hs h
   apply hv _ (mem_filter.mp hr).2 _ (mem_filter.mp hs).2
   intro i
   rw[hm,hm]
   exact h i

end
section
set_option linter.all false
open Finset
open scoped Classical
set_option maxHeartbeats 850000
private abbrev Exponents:=Fin 4 →₀ ℕ

private theorem down_grid(a w:ℕ){i j:Exponents}(h:i≤j)
  (hj:j.degree≤a∧Finsupp.weight Fin.val j≤w):
  i.degree≤a∧Finsupp.weight Fin.val i≤w:=by
 obtain⟨d,rfl⟩:=exists_add_of_le h
 rw[map_add,map_add] at hj
 exact⟨(Nat.le_add_right _ _).trans hj.1,(Nat.le_add_right _ _).trans hj.2⟩

private theorem scale_grid(a w m:ℕ)(hm:0< m)
  (S T:Finset Exponents)
  (hs:∀e,e.degree≤a→Finsupp.weight Fin.val e≤w→e∈S)
  (ht:∀e∈T,e.degree≤a*m∧Finsupp.weight Fin.val e≤w*m):
  T.card≤S.card*m^4:=by
 let Q (e:Exponents):=Finsupp.equivFunOnFinite.symm (fun i=>e i/m)
 let r (e:Exponents):=fun i=>(⟨e i%m,Nat.mod_lt _ hm⟩:Fin m)
 have he (e:Exponents):pack (Q e) (r e)=e:=by
  ext i
  rw[pack_apply]
  simpa[Q,r] using Nat.div_add_mod (e i) m
 have hq (e: ↥T):Q e∈S:=by
  have hj:=ht e e.property
  rw[←he e,pack,map_add,map_add,map_nsmul,map_nsmul,nsmul_eq_mul,
   nsmul_eq_mul,Nat.cast_id,mul_comm a m,mul_comm w m] at hj
  exact hs _ (Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans hj.1) hm)
   (Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans hj.2) hm)
 let φ: ↥T→ ↥S×(Fin 4→Fin m):=fun e=>(⟨Q e,hq e⟩,r e)
 have hi:Function.Injective φ:=by
  intro i j h
  apply Subtype.ext
  simpa only[φ,he] using congrArg (fun z: ↥S×(Fin 4→Fin m)=>pack z.1.val z.2) h
 simpa only[Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin]
  using Fintype.card_le_of_injective φ hi


theorem gridBox_down{a w:ℕ}:
  ∀i j,i≤j→j∈gridBox a w→i∈gridBox a w:=by
 intro i j hij hj
 rw[gridBox_mem] at hj ⊢
 exact down_grid a w hij hj

theorem gridBox_scale{a w m:ℕ}(hm:0< m):
  (gridBox (a*m) (w*m)).card≤(gridBox a w).card*m^4:=by
 apply scale_grid a w m hm
 · intro e he hf
   rw[gridBox_mem]
   exact⟨he,hf⟩
 · intro e he
   rwa[gridBox_mem] at he


end
end
section
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
local notation "Pol" => MvPolynomial (Fin 4)
variable{E:Type} [Field E]{m p N:ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
def topRem(p:ℕ)(F:Pol E)(e:Fin 4 →₀ ℕ):Prop:=
 e∈F.support∧ ∀t∈F.support,remCode p t≤remCode p e

theorem lifted_bound{fee:ℕ}
  (hm:0< m)(W V:ℕ→ Submodule E (Pol E))
  (S T:Finset (Fin 4 →₀ ℕ))
  (hs:∀j<N, ∀F∈W j,F.support⊆S)
  (ht:∀j≤N, ∀F∈V j,F.support⊆T)
  (hz:∀e∈T,monomial e (1:E)∈V 0)
  (hu:∀j<N, ∀F∈W j, ∀r:Fin 4→Fin m,
   F^m*monomial (Finsupp.equivFunOnFinite.symm (fun i=>(r i).val)) (1:E)∈V (j+1))
  (cost:∀{j k:ℕ},j≤N→k≤N →
   ∀F∈V j, ∀G∈V k, ∀e f,topRem p F e→topRem p G f →
   (∀i,e i%p+f i%p<p)→m*j+m*k≤2*fee)
  (ha:∀v:(Fin 4 →₀ ℕ)→ℕ,(∀e∈T, ∀f∈T,
    (∀i,e i%p+f i%p<p)→v e+v f≤2*fee) →
   ∑e∈T,v e≤T.card*fee):
  m*((∑j∈range N,finrank E (W j))*m^4)≤T.card*fee:=by
 let J:ℕ→Finset (Fin 4 →₀ ℕ):=
  fun j=>T.filter (fun e=> ∃F∈V (j+1),topRem p F e)
 let A:=fun e=>(range N).filter (fun j=>e∈J j)
 have lift (e) (he:e∈T):∃j≤N,(A e).card≤j∧ ∃F∈V j,topRem p F e:=by
  rcases (A e).eq_empty_or_nonempty with h|h
  · refine⟨0,Nat.zero_le _,by simp[h],_,hz e he,?_⟩
    simp[topRem]
  let j:=(A e).max' h
  have hj:j∈A e:=max'_mem _ _
  refine⟨j+1,mem_range.mp (mem_filter.mp hj).1,?_,(mem_filter.mp (mem_filter.mp hj).2).2⟩
  have hs':A e⊆range (j+1):=fun i hi=>mem_range.mpr
   (Nat.lt_succ_of_le (le_max' _ _ hi))
  simpa only[card_range] using card_le_card hs'
 have hv:=ha (fun e=>m*(A e).card) (by
  intro e he f hf h
  obtain⟨j,hj,hj',F,hF,hF'⟩:=lift e he
  obtain⟨k,hk,hk',G,hG,hG'⟩:=lift f hf
  exact(Nat.add_le_add (Nat.mul_le_mul_left m hj') (Nat.mul_le_mul_left m hk')).trans
   (cost hj hk _ hF _ hG _ _ hF' hG' h))
 have hsum: ∑e∈T,(A e).card= ∑j∈range N,(J j).card:=by
  simp only[A,Finset.card_filter]
  rw[sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw[←Finset.card_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
 rw[←Finset.mul_sum,hsum] at hv
 apply le_trans _ hv
 rw[Finset.sum_mul]
 apply Nat.mul_le_mul_left
 refine sum_le_sum fun j hj=> ?_
 have h:=mem_range.mp hj
 refine pivot_transfer hm (W j) S (J j) (hs j h) (V (j+1)) (hu j h) ?_
 intro F hF hne
 obtain⟨e,he,hmax⟩:=exists_max_image F.support (remCode p) (support_nonempty.mpr hne)
 exact⟨e,mem_filter.mpr ⟨ht _ h F hF he,F,hF,he,hmax⟩,MvPolynomial.mem_support_iff.mp he⟩

end
end Aster71.Layers.Frob
end
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open scoped Classical
local notation "Pol" => MvPolynomial (Fin 4)
variable{E L J:Type} [Field E][Field L][Algebra E L]
  {x:Fin 4→ L}{P:Ideal (MvPolynomial (Fin 4) E)}
  {T:Finset J}{y:J→Fin 4→E}{B:Box (Fin 4)}
  {s v l:ℕ}{c:ℚ}
def atOrder(E:Type)[Field E][Algebra E L](x:Fin 4→ L)
  (a b j:ℕ):Submodule E (Pol E) where
 carrier:={F | F∈flat.frame E a b ∧
  MvPolynomial.map (algebraMap E L) F∈thick x j}
 add_mem':=by
  rintro F G ⟨hf,hF⟩ ⟨hg,hG⟩
  exact⟨Submodule.add_mem _ hf hg,by rw[map_add];exact Ideal.add_mem _ hF hG⟩
 zero_mem':=⟨Submodule.zero_mem _,by rw[map_zero];exact Ideal.zero_mem _⟩
 smul_mem':=by
  rintro t F ⟨hf,hF⟩
  refine⟨Submodule.smul_mem _ _ hf,?_⟩
  rw[←MvPolynomial.C_mul',map_mul]
  exact Ideal.mul_mem_left _ _ hF

theorem high_power_order{j:ℕ}{F:Pol L}(hf:F∈thick x j)(m:ℕ):
  F^m∈thick x (m*j):=by
 induction m with
 | zero=>
  rw[zero_mul,in_thick]
  intro a ha
  omega
 | succ m ih=>
  rw[pow_succ,Nat.succ_mul]
  exact thick_mul ih hf

variable{p a w m N fee j₀ u v₀:ℕ} [CharP E p]
 {F G:Pol E}{r:Fin 4→ℕ}
private theorem mono_gen(e:Fin 4 →₀ ℕ)(hd:e.degree≤u)
  (hw:Finsupp.weight Fin.val e≤v₀):monomial e (1:E)∈flat.frame E u v₀:=by
 rw[flat.mem_frame,flat_standard.first,flat_standard.second]
 rw[Finsupp.degree_eq_weight_one] at hd
 constructor
 · intro f hf
   exact(mem_singleton.mp (support_monomial_subset hf):f=e).symm ▸ hd
 · intro f hf
   exact(mem_singleton.mp (support_monomial_subset hf):f=e).symm ▸ hw

theorem low_prime_gen(hp₀:0<p){P:Ideal (MvPolynomial (Fin 4) E)}{r:Fin 4→ℕ}
  (ht:∀F∈flat.frame E u v₀,(∀z∈T,eval (y z) F=0)→F=0)
  (hm:∀e∈G.support, ∀i,e i%p=r i)
  (hdeg:∀e∈G.support,e.degree<(u+1)*p∧Finsupp.weight Fin.val e<(v₀+1)*p)
  (hg:G∈P)(hp:P.IsPrime)(hx:∀i,MvPolynomial.X i∉P)
  (hz:∀F∈P, ∀z∈T,eval (y z) F=0):G=0:=by
 refine low_frame (p:=p) (r:=Finsupp.equivFunOnFinite.symm r)
  hp₀ mono_gen ht hm hdeg ?_
 exact fun R he=>hz R (prime_cancel hg hp hx he)

private theorem x_frame(hu:1≤u)(hv:3≤v₀)(i:Fin 4):MvPolynomial.X i∈flat.frame E u v₀:=by
 rw[flat.mem_frame,flat_standard.first,flat_standard.second]
 constructor
 · intro e he
   change e∈(monomial (Finsupp.single i 1) (1:E)).support at he
   rw[mem_singleton.mp (support_monomial_subset he),Finsupp.weight_single,one_smul]
   exact hu
 · intro e he
   change e∈(monomial (Finsupp.single i 1) (1:E)).support at he
   rw[mem_singleton.mp (support_monomial_subset he),Finsupp.weight_single,one_smul]
   exact(Nat.le_of_lt_succ i.isLt).trans hv

theorem first_block(hp₀:0<p)(hu:1≤u)(hv:3≤v₀)
  (ht:∀F∈flat.frame E u v₀,(∀z∈T,eval (y z) F=0)→F=0)
  (hp:P.IsPrime)(hz:∀F∈P, ∀z∈T,eval (y z) F=0)
  (hdeg:∀e∈F.support,e.degree<(u+1)*p∧Finsupp.weight Fin.val e<(v₀+1)*p)
  (hfr:∃e∈F.support, ∀i,e i%p=r i):
  block p r F∉P:=by
 intro he
 have hsub (e:Fin 4 →₀ ℕ) (he:e∈(block p r F).support):
   e∈F.support∧ ∀i,e i%p=r i:=by
  rw[MvPolynomial.mem_support_iff,coeff_block] at he
  split at he
  · exact⟨MvPolynomial.mem_support_iff.mpr he,by assumption⟩
  exact(he rfl).elim
 have hx:∀i,MvPolynomial.X i∉P:=fun i hi=>
  MvPolynomial.X_ne_zero i (ht _ (x_frame hu hv i) (hz _ hi))
 have hb:=low_prime_gen (r:=r) hp₀ ht (fun e h=>(hsub e h).2)
  (fun e h=>hdeg e (hsub e h).1) he hp hx hz
 obtain⟨e,hen,her⟩:=hfr
 have hc:=coeff_block p r F e
 rw[hb,if_pos her] at hc
 exact MvPolynomial.mem_support_iff.mp hen hc.symm


theorem order_collision(hp:0<p)
  (hA:a<(u+1)*p)(hB:w<(v₀+1)*p)
  (hu:1≤u)(hv:3≤v₀)(prime:P.IsPrime)
  (sites:∀F∈P, ∀z∈T,eval (y z) F=0)
  (ht:∀F∈flat.frame E u v₀,(∀z∈T,eval (y z) F=0)→F=0)
  (hx:RingHom.ker (aeval x:Pol E →ₐ[E] L).toRingHom=P)
  (hzero:∀H:Pol E,MvPolynomial.map (algebraMap E L) H∈thick x j₀ →
   ∀r:Fin 4→ℕ,aeval x (block p r H)=0)
  (hfee:j₀≤2*fee+1)
  {j k:ℕ}{e f:Fin 4 →₀ ℕ}
  (hF:F∈atOrder E x a w j)(hG:G∈atOrder E x a w k)
  (he:topRem p F e)(hf:topRem p G f)
  (hc:∀i,e i%p+f i%p<p):j+k≤2*fee:=by
 by_contra! hn
 let r:=fun i=>e i%p
 let t:=fun i=>f i%p
 have hmem:block p (r+t) (F*G)∈P:=by
  rw[←hx,RingHom.mem_ker]
  apply hzero
  rw[map_mul]
  exact thick_anti x (hfee.trans hn) (thick_mul hF.2 hG.2)
 have deg (H:Pol E) (hh:H∈flat.frame E a w) (d) (hd:d∈H.support):
   d.degree<(u+1)*p∧Finsupp.weight Fin.val d<(v₀+1)*p:=by
  obtain⟨hd₁,hd₂⟩:=gridBox_mem.mp (gridBox_frame.mp hh hd)
  exact⟨hd₁.trans_lt hA,hd₂.trans_lt hB⟩
 rw[block_mul (r:=r) (s:=t) hp he.2 hf.2 hc] at hmem
 exact(prime.mem_or_mem hmem).elim
  (first_block (r:=r) hp hu hv ht prime sites (deg _ hF.1) ⟨e,he.1,fun _=>rfl⟩)
  (first_block (r:=t) hp hu hv ht prime sites (deg _ hG.1) ⟨f,hf.1,fun _=>rfl⟩)

theorem dense_bound
  (hp:0<p)(hm:0< m)
  (hA:(a+4)*m<(u+1)*p)(hB:(w+6)*m<(v₀+1)*p)
  (hu:1≤u)(hv:3≤v₀)(prime:P.IsPrime)
  (sites:∀F∈P, ∀z∈T,eval (y z) F=0)
  (ht:∀F∈flat.frame E u v₀,(∀z∈T,eval (y z) F=0)→F=0)
  (hx:RingHom.ker (aeval x:Pol E →ₐ[E] L).toRingHom=P)
  (hzero:∀H:Pol E,MvPolynomial.map (algebraMap E L) H∈thick x j₀ →
   ∀r:Fin 4→ℕ,aeval x (block p r H)=0)
  (hfee:j₀≤2*fee+1)
  (W:ℕ→ Submodule E (Pol E))
  (hsup:∀j<N,W j≤flat.frame E a w)
  (hgen:∀j<N, ∀F∈W j,
   MvPolynomial.map (algebraMap E L) F∈thick x (j+1)):
  m*(∑j∈range N,finrank E (W j))≤(gridBox (a+4) (w+6)).card*fee:=by
 let V:=fun j=>atOrder E x ((a+4)*m) ((w+6)*m) (m*j)
 let S:=gridBox a w
 let T':=gridBox ((a+4)*m) ((w+6)*m)
 have hcap (j) (hj:j<N) (F) (hf:F∈W j):F.support⊆S:=
  gridBox_frame.mp (hsup j hj hf)
 have hv' (j) (_:j≤N) (F) (hf:F∈V j):F.support⊆T':=
  gridBox_frame.mp hf.1
 have hz' (e) (he:e∈T'):monomial e (1:E)∈V 0:=by
  refine⟨gridBox_frame.mpr (support_monomial_subset.trans (singleton_subset_iff.mpr he)),?_⟩
  rw[mul_zero,in_thick]
  intro b hb
  omega

 have hpow (j) (hj:j<N) (F) (hf:F∈W j) (r:Fin 4→Fin m):
   F^m*monomial (Finsupp.equivFunOnFinite.symm (fun i=>(r i).val)) (1:E)
    ∈ V (j+1):=by
  refine⟨gridBox_frame.mpr (gridBox_pack (hsup j hj hf) r),?_⟩
  rw[map_mul,map_pow]
  exact Ideal.mul_mem_right _ _ (high_power_order (hgen j hj _ hf) _)
 have hsum:m*((∑j∈range N,finrank E (W j))*m^4)≤T'.card*fee:=by
  refine lifted_bound (p:=p) (fee:=fee) hm W V S T' hcap hv' hz'
   hpow ?_ (slice (fee:=fee) hp T' gridBox_down)
  intro j k _ _ F hF G hG e f he hf hc
  exact order_collision hp hA hB hu hv prime sites ht hx hzero hfee hF hG he hf hc
 have h':=hsum.trans (Nat.mul_le_mul_right _ (gridBox_scale (a:=a+4) (w:=w+6) hm))
 rw[←Nat.mul_assoc,Nat.mul_right_comm (gridBox (a+4) (w+6)).card] at h'
 exact Nat.le_of_mul_le_mul_right h' (pow_pos hm _)

end Aster71.Layers.Frob
end
end
