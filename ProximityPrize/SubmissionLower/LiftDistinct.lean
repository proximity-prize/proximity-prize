import ProximityPrize.SubmissionLower.LiftWronskian
import ProximityPrize.SubmissionLower.LiftRoots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
namespace baw.Lift.kbJ
set_option autoImplicit false
section
open Polynomial Module
noncomputable section
variable{L:Type*} [Field L]
private theorem mU7(n:ℕ):
  finrank L (Polynomial.degreeLT L n)=n:=by
 rw[(degreeLTEquiv L n).finrank_eq,finrank_pi_fintype]
 simp
private def mVa{q:L[X]}(h:q.Monic):
  L[X] →ₗ[L] Polynomial.degreeLT L q.natDegree:=
 (modByMonicHom q).codRestrict _ (fun p=>by
  rw[mem_degreeLT,←degree_eq_natDegree h.ne_zero]
  exact degree_modByMonic_lt p h)
private theorem mVb{q p:L[X]}(h:q.Monic)
  (hp:mVa h p=0):q∣p:=
 (mem_ker_modByMonic h).mp (LinearMap.mem_ker.mpr (congrArg Subtype.val hp))
theorem mVc{G M₀ M₁:L[X]}(hG:G.Monic)(h₀:M₀.Monic)(h₁:M₁.Monic)
  (W₀ W₁:L[X]):
  ∃V:Submodule L L[X],Module.Finite L V∧3≤finrank L V ∧
   ∀f∈V,f.natDegree≤G.natDegree+M₀.natDegree+M₁.natDegree+2 ∧
    G∣f∧M₀∣derivative (W₀*f)∧M₁∣derivative (W₁*f):=by
 let n:=G.natDegree+M₀.natDegree+M₁.natDegree+3
 let F:=(Polynomial.degreeLT L n).subtype
 let P:=(mVa hG).comp F
 let Q:=(mVa h₀).comp (derivative.comp ((LinearMap.mul L L[X] W₀).comp F))
 let R:=(mVa h₁).comp (derivative.comp ((LinearMap.mul L L[X] W₁).comp F))
 let T:=P.prod (Q.prod R)
 let V:=T.ker.map F
 let e:=Submodule.equivMapOfInjective F (Submodule.subtype_injective _) T.ker
 refine⟨V,Module.Finite.of_surjective e.toLinearMap e.surjective,?_,?_⟩
 · change 3≤finrank L (T.ker.map F)
   refine le_trans (b:=finrank L T.ker) ?_ (le_of_eq e.finrank_eq)
   have hr:=T.finrank_range_add_finrank_ker
   have hp:=Submodule.finrank_le T.range
   rw[mU7] at hr
   rw[Module.finrank_prod,Module.finrank_prod,mU7,mU7,mU7] at hp
   unfold n at hr
   have aux (a b r s t:ℕ) (h:a+b=r+s+t+3) (k:a≤r+(s+t)):3≤b:=by omega
   exact aux _ _ _ _ _ hr hp
 · rintro _ ⟨p,hp,rfl⟩
   have hT:=LinearMap.mem_ker.mp hp
   have hP:P p=0:=congrArg Prod.fst hT
   have hQ:Q p=0:=congrArg (fun t=>t.2.1) hT
   have hR:R p=0:=congrArg (fun t=>t.2.2) hT
   refine⟨?_,mVb hG hP,mVb h₀ hQ,mVb h₁ hR⟩
   by_cases hf:F p=0
   · rw[hf,natDegree_zero];omega
   have hd:=(natDegree_lt_iff_degree_lt hf).mpr (mem_degreeLT.mp p.2)
   unfold n at hd
   omega
theorem mU4{U:L[X]}{β:L}{e:ℕ}
  (hc:∀n:ℕ,0<n→n<e→(n:L)≠0)
  (hd:(Polynomial.X-Polynomial.C β)^(e-1)∣derivative U):
  (Polynomial.X-Polynomial.C β)^e∣U-Polynomial.C (U.eval β):=by
 have dt:=map_dvd (taylorEquiv β) hd
 rw[map_pow] at dt
 change (taylor β (Polynomial.X-Polynomial.C β))^(e-1)∣taylor β (derivative U) at dt
 rw[taylor_X_sub_C,taylor_derivative,X_pow_dvd_iff] at dt
 suffices h:(taylorEquiv β) ((Polynomial.X-Polynomial.C β)^e)∣(taylorEquiv β) (U-Polynomial.C (U.eval β)) from by
  simpa only[AlgEquiv.symm_apply_apply] using map_dvd (taylorEquiv β).symm h
 rw[map_pow]
 change (taylor β (Polynomial.X-Polynomial.C β))^e∣taylor β (U-Polynomial.C (U.eval β))
 rw[taylor_X_sub_C,map_sub,taylor_C,X_pow_dvd_iff]
 intro i hi
 rw[coeff_sub]
 cases i with
 | zero=>simp[taylor_coeff_zero]
 | succ i=>
  have h:=dt i (by omega)
  rw[coeff_derivative] at h
  have hn:(i:L)+1≠0:=by simpa only[Nat.cast_succ] using hc (i+1) (by omega) hi
  simpa[coeff_C] using (mul_eq_zero.mp h).resolve_right hn
end
end
section
open Polynomial Module Finset
open scoped Classical
section
noncomputable section
variable{L:Type*} [Field L][IsAlgClosed L]
def agd(H:L[X]):L[X]:=
 ∏x∈H.roots.toFinset,(Polynomial.X-Polynomial.C x)^(H.roots.count x-1)
theorem mU1(H:L[X]):(agd H).Monic:=
 monic_prod_of_monic _ _ fun x _=>(monic_X_sub_C x).pow _
theorem mU0{H:L[X]}(hm:H.Monic):
  (agd H).natDegree+H.roots.toFinset.card=H.natDegree:=by
 unfold agd
 rw[natDegree_prod_of_monic _ _ (fun x _=>(monic_X_sub_C x).pow _)]
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one]
 have he: ∑x∈H.roots.toFinset,H.roots.count x=H.natDegree:=
  (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
 have hs: ∑x∈H.roots.toFinset,(H.roots.count x-1+1) =
   ∑x∈H.roots.toFinset,H.roots.count x:=by
  refine sum_congr rfl fun x hx=>Nat.sub_add_cancel ?_
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
 rw[sum_add_distrib,he] at hs
 simpa using hs
theorem factorization{H:L[X]}(hm:H.Monic):
  H= ∏x∈H.roots.toFinset,(Polynomial.X-Polynomial.C x)^H.roots.count x:=by
 have ht:=(IsAlgClosed.splits H).eq_prod_roots
 rw[hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at ht
 exact ht
theorem mU8{H:L[X]}(hm:H.Monic){x:L}(hx:x∈H.roots.toFinset):
  ∃N:L[X],H=(Polynomial.X-Polynomial.C x)^H.roots.count x*N ∧
   IsCoprime ((Polynomial.X-Polynomial.C x)^H.roots.count x) N:=by
 let F:=fun y=>(Polynomial.X-Polynomial.C y)^H.roots.count y
 refine⟨∏y∈H.roots.toFinset.erase x,F y,?_,?_⟩
 · exact(factorization hm).trans (Finset.mul_prod_erase _ F hx).symm
 · refine IsCoprime.prod_right fun y hy=> ?_
   exact(Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=L))
    (Finset.mem_erase.mp hy).1.symm).pow
def fits(H B A U:L[X]):Prop:=
 ∀x∈H.roots.toFinset, ∃a:L,
  (Polynomial.X-Polynomial.C x)^H.roots.count x∣B^2*U+C a*A
private theorem mUY{R:Type*} [CommRing R]{D H A B U q r a:R}
  (hq:q*A+r*H=1)(h:D∣H)(h':D∣(-q*B^2)*U-a):
  D∣B^2*U+a*A:=by
 have eq:B^2*U+a*A=r*H*(B^2*U)-((-q*B^2)*U-a)*A:=by
  linear_combination -(B^2*U)*hq
 rw[eq]
 exact dvd_sub ((h.mul_left r).mul_right (B^2*U)) (h'.mul_right A)
theorem mU2{H A B U q r:L[X]}(hm:H.Monic)
  (hc:∀n:ℕ,0<n→n≤H.natDegree→(n:L)≠0)
  (hq:q*A+r*H=1)
  (hd:agd H∣derivative ((-q*B^2)*U)):fits H B A U:=by
 intro x hx
 let F:=(-q*B^2)*U
 have de:(Polynomial.X-Polynomial.C x)^(H.roots.count x-1)∣derivative F:=
  dvd_trans (Finset.dvd_prod_of_mem (fun y=>(Polynomial.X-Polynomial.C y)^(H.roots.count y-1)) hx) hd
 have le:H.roots.count x≤H.natDegree:=by
  rw[(IsAlgClosed.splits H).natDegree_eq_card_roots]
  exact Multiset.count_le_card _ _
 have he:=mU4 (e:=H.roots.count x) (β:=x) (U:=F) (fun n hn hn'=>hc n hn (by omega)) de
 obtain⟨N,eq,_⟩:=mU8 hm hx
 have dH:(Polynomial.X-Polynomial.C x)^H.roots.count x∣H:=⟨N,eq⟩
 refine⟨F.eval x,?_⟩
 exact mUY (B:=B) (U:=U) hq dH he
theorem kek(G:L[X])(H B A:Fin 2→ L[X]){b:ℕ}(hG:G.Monic)
  (hm:∀i,(H i).Monic)
  (hc:∀i, ∀n:ℕ,0<n→n≤(H i).natDegree→(n:L)≠0)
  (ha:∀i,IsCoprime (A i) (H i))
  (hb:∀i,(H i).natDegree≤b+(H i).roots.toFinset.card):
  ∃V:Submodule L L[X],Module.Finite L V∧3≤finrank L V ∧
   ∀U∈V,U.natDegree≤G.natDegree+2*b+2 ∧
     G∣U∧ ∀i,fits (H i) (B i) (A i) U:=by
 obtain⟨q₀,r₀,h₀⟩:=ha 0
 obtain⟨q₁,r₁,h₁⟩:=ha 1
 obtain⟨V,hV,hr,h⟩:=mVc hG (mU1 (H 0)) (mU1 (H 1))
  (-q₀*B 0^2) (-q₁*B 1^2)
 refine⟨V,hV,hr,?_⟩
 intro U hu
 obtain⟨hd,hg,d₀,d₁⟩:=h U hu
 refine⟨?_,hg,?_⟩
 · have:=hb 0
   have:=hb 1
   have:=mU0 (hm 0)
   have:=mU0 (hm 1)
   omega
 intro i
 fin_cases i
 · exact mU2 (hm 0) (hc 0) h₀ d₀
 exact mU2 (hm 1) (hc 1) h₁ d₁
theorem merge{H:L[X]}(hm:H.Monic){n:ℕ}{finalPoly:L[X]}
  (h:∀x∈H.roots.toFinset, ∀N:L[X],
   H=(Polynomial.X-Polynomial.C x)^H.roots.count x*N→IsCoprime ((Polynomial.X-Polynomial.C x)^H.roots.count x) N →
   0<H.roots.count x→((Polynomial.X-Polynomial.C x)^H.roots.count x)^n∣finalPoly):
  H^n∣finalPoly:=by
 have hp:H^n= ∏x∈H.roots.toFinset,((Polynomial.X-Polynomial.C x)^H.roots.count x)^n:=by
  rw[Finset.prod_pow, ←factorization hm]
 rw[hp]
 have cop (x y:L) (e:x≠y):IsCoprime (Polynomial.X-Polynomial.C x) (Polynomial.X-Polynomial.C y):=
  Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=L)) e
 apply Finset.prod_dvd_of_coprime (fun x _ y _ hxy=>((cop x y hxy).pow).pow)
 intro x hx
 obtain⟨N,e,c⟩:=mU8 hm hx
 exact h x hx N e c (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx))
end
end
section
noncomputable section
variable{L:Type*} [Field L][IsAlgClosed L]
theorem mUZ{H M:L[X]}{S:Finset L}{b:ℕ}
  (hm:H.Monic)(he:H=M*∏x∈S,(Polynomial.X-Polynomial.C x))(hb:M.natDegree≤b):
  H.natDegree≤b+H.roots.toFinset.card:=by
 have sub:S⊆H.roots.toFinset:=by
  intro x hx
  rw[Multiset.mem_toFinset,mem_roots hm.ne_zero,←dvd_iff_isRoot]
  rw[he]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hx) _
 calc
  H.natDegree≤M.natDegree+(∏x∈S,(Polynomial.X-Polynomial.C x)).natDegree:=by
   conv_lhs=>rw[he]
   exact natDegree_mul_le
  _≤b+H.roots.toFinset.card:=by
   rw[natDegree_prod_of_monic _ _ (fun x _=>monic_X_sub_C x)]
   apply Nat.add_le_add hb
   simpa using Finset.card_le_card sub
end
end
end
end baw.Lift.kbJ
namespace baw.Lift
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
open K1 (I K p)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR d0b kfX kbG kfL)
open dZX.dZY (dZ1)
open dRo.dRq dRp.adI
open scoped Classical
open dZV (dZZ)
open kbI (line ke7)
open ieG (akH kei beZ keh)
variable{h n C b:ℕ}{D:dZ0 h}{Crt:dZR D}{i:Fin 2}
variable{z:K}{f:Polynomial K}{P:dZ1}{T U:Polynomial L}{j:ℕ}
def Admissible(D:dZ0 h)(z:K)(U:Polynomial L)(i:Fin 2):=
 kbJ.fits (D.block i) (kfL D i (kfX z i)) (D.offset i*D.constant i) U
lemma kfC.kbZ
  (hp:kfC (D.block i) (fuC i Crt) n T P)
  (hr:kbG D z f)(hl:kbR z (a7X f) i j P)
  (hu:Admissible D z U i):
  (D.block i)^n∣T*atL ((tangent U)^[j] P) z (a7X f):=by
 apply kbJ.merge (D.monic i)
 intro x hx N he hc hepos
 obtain⟨a,ha⟩:=hu x hx
 exact hp.mUX hr hl he hc hepos ha
lemma aeH.kcG(m:aeH (D.block i) C b)
  (hv:khl (D.block i) (fuC i Crt) n P)
  (a:ℕ)(hr:kbG D z f)(hu:Admissible D z U i)
  (hl:kbR z (a7X f) i j ((src i)^[a] P)):
  (D.block i)^n∣m.weight a*atL ((tangent U)^[j] ((src i)^[a] P)) z (a7X f):=by
 have hp:=(kfC.start hv).mU9 m.clear i a
 rw[one_mul] at hp
 exact hp.kbZ hr hl hu
lemma kfl{d:ℕ}(hd:d<p):
  ∀i≤d, ∀j≤d,(i:L)=j→i=j:=by
 let:CharP L p:=charP_of_injective_ringHom (algebraMap K L).injective p
 have helper (i j:ℕ) (hj:j≤d) (h:(j:L)=i):j≤ i:=by
  by_contra! lt
  have hz:((j-i:ℕ):L)=0:=by rw[Nat.cast_sub lt.le,h,sub_self]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (show j-i<p by omega)
   ((CharP.cast_eq_zero_iff L p _).mp hz)
 intro i hi j hj eq
 exact Nat.le_antisymm (helper _ _ hi eq) (helper _ _ hj eq.symm)
end
end
section
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open K1 (I K p)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR d0b kfX kbG kfL)
open dZX.dZY (dZ1 fuu hasse2 kdJ kdL kdH kdK kc7)
open dRo.dRq dRp.adI
open scoped Classical
open dZX.dZY (ft7)
open K1 (node)
open dZV (dZZ)
open kbI (line hOl kcp ke6)
open ieG (akH kei beZ keh)
variable{D w t u A₀ A₁ k W m τ C q:ℕ}{P:dZ1}
variable{word:I→ L}{S T:ℕ}{z:K}{f:Polynomial K}
variable{h a b n v j:ℕ}{Dpole:dZ0 h}{Crt:dZR Dpole}
variable{U:Polynomial L}
lemma mU6(m₀:aeH (Dpole.block 0) C q)(m₁:aeH (Dpole.block 1) C q)
  (hres:kbG Dpole z f)
  (h0:P∈ful Crt 0 n 0)
  (h1:P∈ful Crt 1 n 0)
  (hu:∀i,Admissible Dpole z U i)(hc:C≤τ)(ad3:τ*j+C*(a+b)≤v)
  (ih:∀r<j, ∀l d,τ*r+C*(l+d)≤v →
   dZZ (specialize (mixed l d P) z) (a7X f) (r+1)):
  ((Dpole.block 0)^n*(Dpole.block 1)^n) ∣
   (m₀.weight a*m₁.weight b)*atL ((tangent U)^[j] (mixed a b P)) z (a7X f):=by
 apply Dpole.coprime.pow.mul_dvd
 · have hkeep:=kd3 h0 b
   rw[show dZW.ke9 0=1 by decide] at hkeep
   have he:=khl.ke2 hkeep (a:=0) le_rfl
   rw[Function.iterate_zero_apply] at he
   rw[mixed,(kfZ 1 0).iterate_iterate b a,mul_comm (m₀.weight a),mul_assoc]
   apply dvd_mul_of_dvd_right _ _
   apply m₀.kcG he a hres (hu 0)
   intro r l hr hl
   rw[←Function.iterate_add_apply,(kfZ 0 1).iterate_iterate (l+a) b]
   exact ih r hr (l+a) b (mU3 hc hl ad3).1
 · have hkeep:=kd3 h1 a
   rw[show dZW.ke9 1=0 by decide] at hkeep
   have he:=khl.ke2 hkeep (a:=0) le_rfl
   rw[Function.iterate_zero_apply] at he
   rw[mul_assoc]
   apply dvd_mul_of_dvd_right _ _
   apply m₁.kcG he b hres (hu 1)
   intro r l hr hl
   rw[←Function.iterate_add_apply]
   exact ih r hr a (l+b) (mU3 hc hl ad3).2
theorem mU5(m₀:aeH (Dpole.block 0) C q)(m₁:aeH (Dpole.block 1) C q)
  (hP:P∈fub D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈ft7 word S)(hdeg:(a7X f).natDegree≤k)
  (akt:Finset I)(hcard:T≤akt.card)
  (hhits:∀j∈akt,(a7X f).eval (d0b j)=word j)
  (hres:kbG Dpole z f)(hnode:∀i j,(Dpole.block i).eval (d0b j)≠0)
  (h0:P∈ful Crt 0 n 0)
  (h1:P∈ful Crt 1 n 0)
  {b₀:ℕ}(hsize:T+2*b₀+2≤k+τ)(hsmall:h<p)(hspan:T+2*b₀+2<p)
  (hroots:∀i,(Dpole.block i).natDegree≤b₀+(Dpole.block i).roots.toFinset.card)(hl:6≤C)(hc:C≤τ)(hv:v<6*p)
  (hbase:W+v≤S*T+2*h*n)
  (ad3:τ*m+C*(a+b)≤v):
  dZZ (specialize (mixed a b P) z) (a7X f) (m+1):=by
 let B:=Dpole.block 0^n*Dpole.block 1^n
 have hn₀:=(Dpole.monic 0).ne_zero
 have hn₁:=(Dpole.monic 1).ne_zero
 have hB:B≠0:=mul_ne_zero (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁)
 have hd:B.natDegree=2*h*n:=by
  rw[show B=_ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁),
   Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree,Dpole.degree]
  ring
 have hn (i:I):B.eval (d0b i)≠0:=by
  rw[show B=_ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
  exact mul_ne_zero (pow_ne_zero _ (hnode 0 i)) (pow_ne_zero _ (hnode 1 i))
 obtain⟨A,hsub,hcardA⟩:=Finset.exists_subset_card_eq hcard
 let R:=akH d0b A
 have hR:R≠0:=(beZ d0b A).ne_zero
 have hlen:R.natDegree=T:=(kei _ _).trans hcardA
 let:CharP L p:=charP_of_injective_ringHom (algebraMap K L).injective p
 have hh₀ (i) (u:ℕ) (hu:0<u) (ht:u≤(Dpole.block i).natDegree):(u:L)≠0:=by
  rw[Dpole.degree] at ht
  exact fun cz=>Nat.not_dvd_of_pos_of_lt hu (lt_of_le_of_lt ht hsmall)
   ((CharP.cast_eq_zero_iff L p _).mp cz)
 obtain⟨V,fh,rank,hvDir⟩:=kbJ.kek R Dpole.block
  (fun i=>kfL Dpole i (kfX z i)) (fun i=>Dpole.offset i*Dpole.constant i)
  (beZ d0b A) Dpole.monic hh₀ Dpole.determinant hroots
 letI:=fh
 have hdV (U) (hu:U∈V):U.natDegree≤T+2*b₀+2:=(hvDir U hu).1.trans (by omega)
 have hz (s:ℕ):∀l d,τ*s+C*(l+d)≤v →
   dZZ (specialize (mixed l d P) z) (a7X f) (s+1):=by
  induction s using Nat.strong_induction_on with
  | ind s ih=>
   intro l d hs
   apply kbI.ke7 _ _ V rank hdV (kfl hspan)
   intro U hu j hj
   have hjm:j≤ s:=Nat.le_of_lt_succ hj
   have hjt:=Nat.mul_le_mul_left τ hjm
   have hc':τ*j+C*(l+d)≤v:=by omega
   have hjp:j<p:=by
    have:=Nat.mul_le_mul_right j (hl.trans hc)
    omega
   have hU:=(hdV U hu).trans hsize
   have hr:R∣U:=(hvDir U hu).2.1
   have hmatch:∀i,Admissible Dpole z U i:=(hvDir U hu).2.2
   have he:atL ((tangent U)^[j] (mixed l d P)) z (a7X f)=0:=by
    apply khC (kex hP l d) hk hW (keC hp l d) hdeg A hcardA
     (fun i hi=>hhits i (hsub hi)) hB (mul_ne_zero (m₀.khx l) (m₁.khx d))
     hn hr hU (mU6 m₀ m₁ hres h0 h1 hmatch hc hc' (fun r hr=>ih r (by omega)))
    rw[hd,Polynomial.natDegree_mul (m₀.khx l) (m₁.khx d)]
    have:=m₀.khw l
    have:=m₁.khw d
    rw[Nat.mul_add] at hc'
    omega
   rw[kgI] at he
   exact(mul_eq_zero.mp he).resolve_left (kdg hjp).ne_zero
 exact hz m a b ad3
end
end
end baw.Lift
