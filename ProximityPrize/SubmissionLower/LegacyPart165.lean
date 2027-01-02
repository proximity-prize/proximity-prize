-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart156
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace dRo.dRr
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Polynomial MvPolynomial Finset
open K1 (I K)
open a6C (L)
open dZW (ftJ d0b)
open dZX.dZY (dZ1 ftH ftU ft0 ftM ftL ft7)
open scoped Polynomial BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
def ftm(D w t u:ℕ)(e:Fin 3 →₀ ℕ):Prop:=
 e 0+e 1+e 2≤D∧e 1+e 2≤t∧e 2≤u∧e 1+2*e 2≤w
instance muQ (D w t u:ℕ) (e:Fin 3 →₀ ℕ):
  Decidable (ftm D w t u e):=by
 unfold ftm;infer_instance
def ftI(A₀ A₁:ℕ)(u:Fin 2 →₀ ℕ):Prop:=
 u 0≤A₀∧u 1≤A₁
instance muP (A₀ A₁:ℕ) (u:Fin 2 →₀ ℕ):
  Decidable (ftI A₀ A₁ u):=by
 unfold ftI;infer_instance
def fuL(S q w t u:ℕ):ℕ:=
 let q₀:=min q t
 ∑a∈Finset.range (min q₀ w+1),
  let r:=min a (min (w-a) u)
  ∑i∈Finset.range (r+1),
   ((S:ℤ)-q+w-2*a+r-2*i-max 0 ((w:ℤ)-q₀-r+i)).toNat
def ftx(S D w t u:ℕ):ℕ:=
 ∑q∈Finset.range (D+1),fuL S q w t u
def mu2(q w t u:ℕ):ℕ:=
 let e:=min q t
 ∑i∈Finset.range (min e (min (w/2) u)+1),(min (e-i) (w-2*i)+1)
def mu3(q w t u:ℕ):ℕ:=
 let e:=min q t
 ∑i∈Finset.range (min e (min (w/2) u)+1),
  let m:=min (e-i) (w-2*i)
  m*(m+1)/2+2*i*(m+1)
def fup(D w t u:ℕ):ℕ:= ∑q∈Finset.range (D+1),mu2 q w t u
def fuq(D w t u:ℕ):ℕ:= ∑q∈Finset.range (D+1),q*mu2 q w t u
def fur(D w t u:ℕ):ℕ:= ∑q∈Finset.range (D+1),mu3 q w t u
noncomputable section
section BasisInER
open Classical
variable(F:Type*)[Field F]
abbrev mt7(F:Type*) [CommRing F]:=MvPolynomial (Fin 2) F
def muF(m:Fin 2 →₀ ℕ):ℕ:=m 0+2*m 1
def muj(m:Fin 2 →₀ ℕ):Lex (ℕ×ℤ):=toLex (muF m, -(m 1:ℤ))
def mux(x y:ℕ):Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![x,y]
@[simp] private lemma muz (x y:ℕ):mux x y 0=x:=rfl
@[simp] private lemma muy (x y:ℕ):mux x y 1=y:=rfl
private lemma muG(x y:ℕ):muF (mux x y)=x+2*y:=rfl
private lemma mun:Function.Injective muj:=by
 intro m₁ m₂ h
 have hp:(muF m₁, -(m₁ 1:ℤ))=(muF m₂, -(m₂ 1:ℤ)):=ofLex_inj.mpr h
 have hw:m₁ 0+2*m₁ 1=m₂ 0+2*m₂ 1:=congrArg Prod.fst hp
 have hy: -(m₁ 1:ℤ)= -(m₂ 1:ℤ):=congrArg Prod.snd hp
 ext j;fin_cases j<;>simp<;>omega
def mt8(f:mt7 F)(m:Fin 2 →₀ ℕ)(c:F):Prop:=
 c≠0∧f.coeff m=c∧ ∀m'∈f.support,m'≠m→muj m< muj m'
private lemma muo(a b:Fin 2 →₀ ℕ):
  muj a< muj b↔muF a< muF b∨(muF a=muF b∧ -(a 1:ℤ) < -(b 1:ℤ)):=
 Prod.Lex.lt_iff
private lemma muk{a b c:Fin 2 →₀ ℕ}(h:muj a< muj b):
  muj (a+c)< muj (b+c):=by
 rw[muo] at h ⊢
 have hw1:muF (a+c)=muF a+muF c:=by unfold muF;simp;ring
 have hw2:muF (b+c)=muF b+muF c:=by unfold muF;simp;ring
 rcases h with hlt | ⟨heq,hlt⟩
 · left;omega
 · right;refine⟨by omega, ?_⟩;simp;omega
private lemma mum{a₁ b₁ a₂ b₂:Fin 2 →₀ ℕ}
  (h₁:a₁=b₁∨muj a₁< muj b₁)
  (h₂:a₂=b₂∨muj a₂< muj b₂)
  (hne:a₁+a₂≠b₁+b₂):
  muj (a₁+a₂)< muj (b₁+b₂):=by
 rcases h₁ with rfl | h1<;>rcases h₂ with rfl | h2
 · exact(hne rfl).elim
 · simpa only[add_comm] using muk (c:=a₁) h2
 · exact muk (c:=a₂) h1
 · exact(muk (c:=a₂) h1).trans (by simpa only[add_comm] using muk (c:=b₁) h2)
private theorem muL:mt8 F (1:mt7 F) 0 1:=by
 refine⟨one_ne_zero,by simp,fun m' hm' hne=> ?_⟩
 rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_one] at hm'
 split_ifs at hm' with h
 · exact(hne h.symm).elim
 · exact(hm' rfl).elim
private theorem muK{f g:mt7 F}{mf mg:Fin 2 →₀ ℕ}{cf cg:F}
  (hf:mt8 F f mf cf)(hg:mt8 F g mg cg):
  mt8 F (f*g) (mf+mg) (cf*cg):=by
 have hle_f:∀m∈f.support,m=mf∨muj mf< muj m:=
  fun m hm=>if h:m=mf then Or.inl h else Or.inr (hf.2.2 m hm h)
 have hle_g:∀m∈g.support,m=mg∨muj mg< muj m:=
  fun m hm=>if h:m=mg then Or.inl h else Or.inr (hg.2.2 m hm h)
 refine⟨mul_ne_zero hf.1 hg.1, ?_, ?_⟩
 · rw[MvPolynomial.coeff_mul,Finset.sum_eq_single (mf,mg)]
   · rw[hf.2.1,hg.2.1]
   · rintro ⟨a,b⟩ hab hne
     rw[Finset.mem_antidiagonal] at hab
     by_cases ha:a∈f.support
     · by_cases hb:b∈g.support
       · exfalso
         rcases hle_f a ha with rfl | h1
         · apply hne;exact Prod.ext rfl (add_left_cancel hab)
         · rcases hle_g b hb with rfl | h2
           · apply hne;exact Prod.ext (add_right_cancel hab) rfl
           · have hlt:=(muk (c:=mg) h1).trans
              (by simpa only[add_comm] using muk (c:=a) h2)
             rw[hab] at hlt
             exact lt_irrefl _ hlt
       · rw[MvPolynomial.notMem_support_iff.mp hb,mul_zero]
     · rw[MvPolynomial.notMem_support_iff.mp ha,zero_mul]
   · intro hnot;exact(hnot (Finset.mem_antidiagonal.mpr rfl)).elim
 · intro m' hm' hne
   rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_mul] at hm'
   obtain⟨⟨a,b⟩,hab,hnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hm'
   rw[Finset.mem_antidiagonal] at hab
   have ha:a∈f.support:=MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
   have hb:b∈g.support:=MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
   rw[←hab] at hne ⊢
   exact mum ((hle_f a ha).imp Eq.symm id) ((hle_g b hb).imp Eq.symm id) hne.symm
private theorem muM{f:mt7 F}{mf:Fin 2 →₀ ℕ}{cf:F}
  (hf:mt8 F f mf cf)(k:ℕ):
  mt8 F (f^k) (k•mf) (cf^k):=by
 induction k with
 | zero=>simpa using muL F
 | succ k ih=>
  rw[pow_succ,pow_succ,succ_nsmul]
  exact muK F ih hf
def muZ:mt7 F:=1-MvPolynomial.X 0+MvPolynomial.X 1
def muY:mt7 F:=muZ F*MvPolynomial.X 0
def muU:mt7 F:=muZ F-1
def mu0:mt7 F:=muZ F*muU F+muY F
def muV:mt7 F:=muU F+muY F
private lemma mup:mt8 F (MvPolynomial.X 0:mt7 F) (mux 1 0) 1:=by
 refine⟨one_ne_zero, ?_,fun m' hm' hne=> ?_⟩
 · have h:mux 1 0=Finsupp.single (0:Fin 2) 1:=by ext j;fin_cases j<;>simp
   rw[h,MvPolynomial.coeff_X];simp
 · rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X] at hm'
   split_ifs at hm' with h
   · exfalso;apply hne;rw[←h];ext j;fin_cases j<;>simp
   · exact(hm' rfl).elim
private lemma muq:mt8 F (MvPolynomial.X 1:mt7 F) (mux 0 1) 1:=by
 refine⟨one_ne_zero, ?_,fun m' hm' hne=> ?_⟩
 · have h:mux 0 1=Finsupp.single (1:Fin 2) 1:=by ext j;fin_cases j<;>simp
   rw[h,MvPolynomial.coeff_X];simp
 · rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X] at hm'
   split_ifs at hm' with h
   · exfalso;apply hne;rw[←h];ext j;fin_cases j<;>simp
   · exact(hm' rfl).elim
private lemma muv:mt8 F (muZ F) (mux 0 0) 1:=by
 have h0:mux 0 0=0:=by ext j;fin_cases j<;>simp
 refine⟨one_ne_zero, ?_,fun m' hm' hne=> ?_⟩
 · rw[muZ,h0,MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_one,
    MvPolynomial.coeff_X,MvPolynomial.coeff_X]
   have h00:(0:Fin 2 →₀ ℕ)≠Finsupp.single 0 1:=by
    intro h;have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) h;simp at this
   have h01:(0:Fin 2 →₀ ℕ)≠Finsupp.single 1 1:=by
    intro h;have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 1) h;simp at this
   simp[h00.symm,h01.symm]
 · rw[muo];left
   rw[h0];change 0< muF m'
   by_contra hle
   have hw:muF m'=0:=by omega
   apply hne;rw[h0];ext j;fin_cases j<;>unfold muF at hw<;>simp<;>omega
private lemma muu:mt8 F (muY F) (mux 1 0) 1:=by
 have h:=muK F (muv F) (mup F)
 have heq:mux 0 0+mux 1 0=mux 1 0:=by ext j;fin_cases j<;>simp
 simpa only[muY,heq,one_mul] using h
private lemma mur:mt8 F (muU F) (mux 1 0) (-1):=by
 have hform:muU F= -MvPolynomial.X 0+MvPolynomial.X 1:=by unfold muU muZ;ring
 have hs0:mux 1 0=Finsupp.single (0:Fin 2) 1:=by ext j;fin_cases j<;>simp
 refine⟨neg_ne_zero.mpr one_ne_zero, ?_,fun m' hm' hne=> ?_⟩
 · rw[hform,hs0,MvPolynomial.coeff_add,MvPolynomial.coeff_neg,MvPolynomial.coeff_X,
    MvPolynomial.coeff_X]
   have hne01:Finsupp.single (1:Fin 2) 1≠Finsupp.single (0:Fin 2) 1:=by
    intro h;have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) h;simp at this
   simp[hne01]
 · rw[MvPolynomial.mem_support_iff,hform,MvPolynomial.coeff_add,MvPolynomial.coeff_neg,
    MvPolynomial.coeff_X,MvPolynomial.coeff_X] at hm'
   by_cases h1:Finsupp.single (0:Fin 2) 1=m'
   · exact(hne (h1.symm.trans hs0.symm)).elim
   · by_cases h2:Finsupp.single (1:Fin 2) 1=m'
     · subst h2;rw[muo];left;simp[muF]
     · simp[h1,h2] at hm'
private lemma muw:mt8 F (mu0 F) (mux 0 1) 1:=by
 have hform:mu0 F=muZ F*MvPolynomial.X 1:=by
  unfold mu0 muU muY muZ;ring
 have h:=muK F (muv F) (muq F)
 have heq:mux 0 0+mux 0 1=mux 0 1:=by ext j;fin_cases j<;>simp
 simpa only[hform,heq,one_mul] using h
private lemma mus:mt8 F (muV F) (mux 0 1) 1:=by
 have hform:muV F=MvPolynomial.X 1-MvPolynomial.X 0^2+MvPolynomial.X 0*MvPolynomial.X 1:=by
  unfold muV muU muY muZ;ring
 have hs1:mux 0 1=Finsupp.single (1:Fin 2) 1:=by ext j;fin_cases j<;>simp
 have hs2:mux 2 0=Finsupp.single (0:Fin 2) 2:=by ext j;fin_cases j<;>simp
 have hs3:mux 1 1=Finsupp.single (0:Fin 2) 1+Finsupp.single (1:Fin 2) 1:=by
  ext j;fin_cases j<;>simp
 have hX2:(MvPolynomial.X 0:mt7 F)^2=MvPolynomial.monomial (mux 2 0) 1:=by
  rw[MvPolynomial.X_pow_eq_monomial,hs2]
 have hX01:(MvPolynomial.X 0:mt7 F)*MvPolynomial.X 1=MvPolynomial.monomial (mux 1 1) 1:=by
  rw[MvPolynomial.X,MvPolynomial.X,MvPolynomial.monomial_mul_monomial,mul_one,hs3]
 have hX1:(MvPolynomial.X 1:mt7 F)=MvPolynomial.monomial (mux 0 1) 1:=by
  rw[MvPolynomial.X,hs1]
 have hform':muV F=MvPolynomial.monomial (mux 0 1) 1 -
   MvPolynomial.monomial (mux 2 0) 1+MvPolynomial.monomial (mux 1 1) 1:=by
  rw[hform,hX01,hX1,hX2]
 have hne12:mux 0 1≠mux 2 0:=by
  intro h;have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 1) h;simp at this
 have hne13:mux 0 1≠mux 1 1:=by
  intro h;have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) h;simp at this
 refine⟨one_ne_zero, ?_,fun m' hm' hne=> ?_⟩
 · rw[hform',MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
   simp[hne12.symm,hne13.symm]
 · rw[MvPolynomial.mem_support_iff,hform',MvPolynomial.coeff_add,MvPolynomial.coeff_sub,
    MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial] at hm'
   by_cases h1:mux 0 1=m'
   · exact(hne h1.symm).elim
   · by_cases h2:mux 2 0=m'
     · subst h2;rw[muo];right;refine⟨by simp[muF],by simp⟩
     · by_cases h3:mux 1 1=m'
       · subst h3;rw[muo];left;simp[muF]
       · simp[h1,h2,h3] at hm'
def mt9(q₀ w u a i:ℕ):mt7 F:=
 let p₀:=w-q₀
 let r:=min a (min (w-a) u)
 let j':=r-i
 let lam:=min i (p₀-j')
 muZ F^((p₀-j')-lam)*muY F^j'*muU F^(a-j'-i) *
  mu0 F^lam*muV F^(i-lam)
theorem mua{q₀ w u a i:ℕ}(hi:i≤ min a (min (w-a) u)):
  mt8 F (mt9 F q₀ w u a i) (mux (a-i) i)
   ((-1:F)^(a-(min a (min (w-a) u)-i)-i)):=by
 unfold mt9
 set p₀:=w-q₀
 set r:=min a (min (w-a) u)
 set j':=r-i
 set lam:=min i (p₀-j')
 have h1:=muM F (muv F) ((p₀-j')-lam)
 have h2:=muM F (muu F) j'
 have h3:=muM F (mur F) (a-j'-i)
 have h4:=muM F (muw F) lam
 have h5:=muM F (mus F) (i-lam)
 have hall:=muK F (muK F (muK F (muK F h1 h2) h3) h4) h5
 have hcoeff:(1:F)^((p₀-j')-lam)*(1:F)^j' *
   (-1:F)^(a-j'-i)*(1:F)^lam*(1:F)^(i-lam) =
   (-1:F)^(a-j'-i):=by simp
 have hmon:((p₀-j')-lam)•mux 0 0+j'•mux 1 0+(a-j'-i)•mux 1 0 +
   lam•mux 0 1+(i-lam)•mux 0 1=mux (a-i) i:=by
  ext k;fin_cases k<;>simp[mux]<;>omega
 rw[hcoeff,hmon] at hall
 exact hall
def muN(q₀ w u:ℕ)(h_var:ℤ):Finset (ℕ×ℕ):=
 ((Finset.range (w+1)) ×ˢ (Finset.range (u+1))).filter fun p=>
  let c:=p.1;let j':=p.2
  c+2*j'≤w∧w-q₀≤c+j'∧(c:ℤ)≤(w:ℤ)-h_var
def muc(q₀ w u:ℕ)(h_var:ℤ):Finset (ℕ×ℕ):=
 ((Finset.range (min q₀ w+1)) ×ˢ (Finset.range (u+1))).filter fun p=>
  let a:=p.1;let i:=p.2
  let r:=min a (min (w-a) u)
  let j':=r-i
  i≤r∧h_var≤(w:ℤ)-a+j'-((w-q₀)-j':ℕ)
theorem mud(q₀ w u:ℕ)(h_var:ℤ):
  (muc q₀ w u h_var).card=(muN q₀ w u h_var).card:=by
 set p₀:=w-q₀
 refine Finset.card_bij (fun p _=>
  let a:=p.1;let i:=p.2;let r:=min a (min (w-a) u);let j':=r-i
  (a-j'+(p₀-j'),j')) ?_ ?_ ?_
 · intro p hp
   simp only[muc,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp
   obtain⟨⟨ha,_⟩,hir,hh⟩:=hp
   simp only[muN,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
   omega
 · intro p₁ hp₁ p₂ hp₂ heq
   simp only[muc,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp₁ hp₂
   have hj:(min p₁.1 (min (w-p₁.1) u)-p₁.2)=(min p₂.1 (min (w-p₂.1) u)-p₂.2):=
    congrArg Prod.snd heq
   have hc:p₁.1-(min p₁.1 (min (w-p₁.1) u)-p₁.2) +
     (p₀-(min p₁.1 (min (w-p₁.1) u)-p₁.2)) =
    p₂.1-(min p₂.1 (min (w-p₂.1) u)-p₂.2) +
     (p₀-(min p₂.1 (min (w-p₂.1) u)-p₂.2)):=congrArg Prod.fst heq
   ext<;>omega
 · intro q hq
   simp only[muN,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hq
   obtain⟨⟨hc,hj⟩,h2,hp0,hh⟩:=hq
   let a:=q.1+q.2-(p₀-q.2)
   let r:=min a (min (w-a) u)
   let i:=r-q.2
   refine⟨(a,i), ?_, ?_⟩
   · simp only[muc,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
     refine⟨⟨?_, ?_⟩, ?_, ?_⟩<;>omega
   · ext<;>dsimp only[a,r,i]<;>omega
def muO(q₀ w u:ℕ)(h_var:ℤ):Submodule F (mt7 F):=
 Submodule.span F ((muN q₀ w u h_var).image fun p=>muZ F^p.1*muY F^p.2)
private lemma muX(k:ℕ):
  muU F^k∈Submodule.span F ((Finset.range (k+1)).image fun c=>muZ F^c):=by
 have h:muU F^k= ∑c∈Finset.range (k+1),
   ((-1:F)^(k-c)*(k.choose c:F))•(muZ F^c):=by
  rw[muU,sub_eq_add_neg,add_pow]
  refine Finset.sum_congr rfl fun c _=> ?_
  rw[Algebra.smul_def,map_mul,map_pow,map_neg,map_one,map_natCast]
  ring
 rw[h]
 exact Submodule.sum_mem _ fun c hc=>Submodule.smul_mem _ _
  (Submodule.subset_span (Finset.mem_image.mpr ⟨c,hc,rfl⟩))
private lemma mu1(k:ℕ):
  mu0 F^k∈Submodule.span F
   ((((Finset.range (k+1)) ×ˢ (Finset.range (2*k+1))).filter
    (fun p=>k-p.1≤p.2∧p.2≤2*(k-p.1))).image
    fun p=>muZ F^p.2*muY F^p.1):=by
 have h:mu0 F^k= ∑b∈Finset.range (k+1),
   ((k.choose b:F)•((muZ F^(k-b)*muU F^(k-b))*muY F^b)):=by
  rw[mu0,add_comm,add_pow]
  refine Finset.sum_congr rfl fun b _=> ?_
  rw[mul_pow,Algebra.smul_def,map_natCast];ring
 rw[h]
 refine Submodule.sum_mem _ fun b hb=>Submodule.smul_mem _ _ ?_
 rw[Finset.mem_range] at hb
 have ha0:muU F^(k-b)∈Submodule.span F
   ((Finset.range (k-b+1)).image fun c=>muZ F^c):=muX F (k-b)
 let M:mt7 F →ₗ[F] mt7 F:=LinearMap.mulLeft F (muZ F^(k-b)*muY F^b)
 have heq:muZ F^(k-b)*muU F^(k-b)*muY F^b=M (muU F^(k-b)):=by
  change _=(muZ F^(k-b)*muY F^b)*muU F^(k-b);ring
 rw[heq]
 have hsub:Submodule.map M (Submodule.span F (((Finset.range (k-b+1)).image fun c=>muZ F^c):Set (mt7 F))) ≤
   Submodule.span F
    ((((Finset.range (k+1)) ×ˢ (Finset.range (2*k+1))).filter
     (fun p=>k-p.1≤p.2∧p.2≤2*(k-p.1))).image
     fun p=>muZ F^p.2*muY F^p.1:Set (mt7 F)):=by
  rw[Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,hx,rfl⟩
  rw[Finset.mem_coe,Finset.mem_image] at hx
  obtain⟨c,hc,rfl⟩:=hx
  rw[Finset.mem_range] at hc
  change (muZ F^(k-b)*muY F^b)*muZ F^c∈_
  have hmul:(muZ F^(k-b)*muY F^b)*muZ F^c =
    muZ F^(k-b+c)*muY F^b:=by rw[pow_add];ring
  rw[hmul]
  exact Submodule.subset_span (Finset.mem_image.mpr ⟨(b,k-b+c),by
   simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range];omega,rfl⟩)
 exact hsub (Submodule.mem_map_of_mem ha0)
private lemma muW(k:ℕ):
  muV F^k∈Submodule.span F
   ((((Finset.range (k+1)) ×ˢ (Finset.range (k+1))).filter
    (fun p=>p.2≤k-p.1)).image
    fun p=>muZ F^p.2*muY F^p.1):=by
 have h:muV F^k= ∑b∈Finset.range (k+1),
   ((k.choose b:F)•(muU F^(k-b)*muY F^b)):=by
  rw[muV,add_comm,add_pow]
  refine Finset.sum_congr rfl fun b _=> ?_
  rw[Algebra.smul_def,map_natCast];ring
 rw[h]
 refine Submodule.sum_mem _ fun b hb=>Submodule.smul_mem _ _ ?_
 rw[Finset.mem_range] at hb
 have ha0:=muX F (k-b)
 let M:mt7 F →ₗ[F] mt7 F:=LinearMap.mulLeft F (muY F^b)
 have heq:muU F^(k-b)*muY F^b=M (muU F^(k-b)):=by
  change _=muY F^b*muU F^(k-b);ring
 rw[heq]
 have hsub:Submodule.map M (Submodule.span F (((Finset.range (k-b+1)).image fun c=>muZ F^c):Set (mt7 F))) ≤
   Submodule.span F
    ((((Finset.range (k+1)) ×ˢ (Finset.range (k+1))).filter
     (fun p=>p.2≤k-p.1)).image
     fun p=>muZ F^p.2*muY F^p.1:Set (mt7 F)):=by
  rw[Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,hx,rfl⟩
  rw[Finset.mem_coe,Finset.mem_image] at hx
  obtain⟨c,hc,rfl⟩:=hx
  rw[Finset.mem_range] at hc
  change muY F^b*muZ F^c∈_
  rw[mul_comm]
  exact Submodule.subset_span (Finset.mem_image.mpr ⟨(b,c),by
   simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range];omega,rfl⟩)
 exact hsub (Submodule.mem_map_of_mem ha0)
private lemma muT{S₁ S₂:Set (mt7 F)}{W:Submodule F (mt7 F)}
  (hmul:∀x∈S₁, ∀y∈S₂,x*y∈W)
  {a b:mt7 F}(ha:a∈Submodule.span F S₁)(hb:b∈Submodule.span F S₂):
  a*b∈W:=by
 refine Submodule.span_induction (p:=fun x _=>x*b∈W) ?_ ?_ ?_ ?_ ha
 · intro x hx
   refine Submodule.span_induction (p:=fun y _=>x*y∈W) ?_ ?_ ?_ ?_ hb
   · exact fun y hy=>hmul x hx y hy
   · rw[mul_zero];exact Submodule.zero_mem _
   · intro y₁ y₂ _ _ h1 h2;rw[mul_add];exact Submodule.add_mem _ h1 h2
   · intro c y _ hy;rw[mul_smul_comm];exact Submodule.smul_mem _ c hy
 · rw[zero_mul];exact Submodule.zero_mem _
 · intro x₁ x₂ _ _ h1 h2;rw[add_mul];exact Submodule.add_mem _ h1 h2
 · intro c x _ hx;rw[smul_mul_assoc];exact Submodule.smul_mem _ c hx
theorem mub{q₀ w u:ℕ}{h_var:ℤ}{p:ℕ×ℕ}
  (hp:p∈muc q₀ w u h_var):
  mt9 F q₀ w u p.1 p.2∈muO F q₀ w u h_var:=by
 simp only[muc,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp
 obtain⟨⟨ha,_⟩,hir,hh⟩:=hp
 set a:=p.1;set i:=p.2
 set p₀:=w-q₀
 set r:=min a (min (w-a) u)
 set j':=r-i
 set lam:=min i (p₀-j')
 unfold mt9
 set S_A:=((Finset.range (a-j'-i+1)).image fun c=>muZ F^c:Finset (mt7 F))
 set S_Y:=((((Finset.range (lam+1)) ×ˢ (Finset.range (2*lam+1))).filter
  (fun q=>lam-q.1≤q.2∧q.2≤2*(lam-q.1))).image
  fun q=>muZ F^q.2*muY F^q.1:Finset (mt7 F))
 set S_B:=((((Finset.range (i-lam+1)) ×ˢ (Finset.range (i-lam+1))).filter
  (fun q=>q.2≤(i-lam)-q.1)).image
  fun q=>muZ F^q.2*muY F^q.1:Finset (mt7 F))
 have h1:muU F^(a-j'-i)∈Submodule.span F (S_A:Set (mt7 F)):=
  muX F (a-j'-i)
 have h2:mu0 F^lam∈Submodule.span F (S_Y:Set (mt7 F)):=
  mu1 F lam
 have h3:muV F^(i-lam)∈Submodule.span F (S_B:Set (mt7 F)):=
  muW F (i-lam)
 set S_AY:Set (mt7 F):=
  {x | ∃c₀ b₁ c₁,c₀≤a-j'-i∧b₁≤lam∧lam-b₁≤c₁∧c₁≤2*(lam-b₁) ∧
   x=muZ F^(c₀+c₁)*muY F^b₁}
 have h12:muU F^(a-j'-i)*mu0 F^lam∈Submodule.span F S_AY:=by
  refine muT F ?_ h1 h2
  rintro _ hx _ hy
  rw[Finset.mem_coe,Finset.mem_image] at hx hy
  obtain⟨c₀,hc₀,rfl⟩:=hx
  obtain⟨⟨b₁,c₁⟩,hbc₁,rfl⟩:=hy
  rw[Finset.mem_range] at hc₀
  simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hbc₁
  refine Submodule.subset_span ⟨c₀,b₁,c₁,by omega,by omega,hbc₁.2.1,hbc₁.2.2, ?_⟩
  rw[pow_add];ring
 have hpre:muZ F^((p₀-j')-lam)*muY F^j'*muU F^(a-j'-i) *
   mu0 F^lam*muV F^(i-lam) =
   (muZ F^((p₀-j')-lam)*muY F^j') *
   ((muU F^(a-j'-i)*mu0 F^lam)*muV F^(i-lam)):=by ring
 rw[hpre]
 let M:mt7 F →ₗ[F] mt7 F:=LinearMap.mulLeft F (muZ F^((p₀-j')-lam)*muY F^j')
 change M ((muU F^(a-j'-i)*mu0 F^lam)*muV F^(i-lam)) ∈
  muO F q₀ w u h_var
 have h123:(muU F^(a-j'-i)*mu0 F^lam)*muV F^(i-lam) ∈
   (muO F q₀ w u h_var).comap M:=by
  refine muT F ?_ h12 h3
  rintro _ ⟨c₀,b₁,c₁,hc₀,hb₁,hlo₁,hhi₁,rfl⟩ _ hy
  rw[Finset.mem_coe,Finset.mem_image] at hy
  obtain⟨⟨b₂,c₂⟩,hbc₂,rfl⟩:=hy
  simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hbc₂
  change (muZ F^((p₀-j')-lam)*muY F^j') *
   ((muZ F^(c₀+c₁)*muY F^b₁)*(muZ F^c₂*muY F^b₂))∈muO F q₀ w u h_var
  have hcomb:(muZ F^((p₀-j')-lam)*muY F^j') *
    ((muZ F^(c₀+c₁)*muY F^b₁)*(muZ F^c₂*muY F^b₂)) =
    muZ F^(((p₀-j')-lam)+c₀+c₁+c₂)*muY F^(j'+b₁+b₂):=by
   simp only[pow_add];ring
  rw[hcomb]
  refine Submodule.subset_span (Finset.mem_image.mpr ⟨(((p₀-j')-lam)+c₀+c₁+c₂,j'+b₁+b₂), ?_,rfl⟩)
  simp only[muN,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  refine⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩<;>omega
 exact h123
private lemma muh(M:ℕ)(h:mt7 F)(m:Fin 2 →₀ ℕ):
  (∑k∈h.support.filter (fun k=>muF k<M),MvPolynomial.monomial k (h.coeff k)).coeff m =
   if muF m<M then h.coeff m else 0:=by
 rw[MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial]
 by_cases hm:m∈h.support.filter (fun k=>muF k<M)
 · rw[Finset.sum_eq_single m]
   · simp[(Finset.mem_filter.mp hm).2]
   · intro b _ hbm;simp[hbm]
   · intro h';exact absurd hm h'
 · rw[Finset.sum_eq_zero]
   · simp only[Finset.mem_filter,MvPolynomial.mem_support_iff,not_and] at hm
     split_ifs with hw
     · by_contra hnz;exact hm (Ne.symm hnz) hw
     · rfl
   · intro b hb;have hbm:b≠m:=fun h=>hm (h ▸ hb);simp[hbm]
def muB(M:ℕ):mt7 F →ₗ[F] mt7 F where
 toFun f:= ∑m∈f.support.filter (fun m=>muF m<M),MvPolynomial.monomial m (f.coeff m)
 map_add' f g:=by
  apply MvPolynomial.ext;intro m
  rw[MvPolynomial.coeff_add,muh,muh,muh,
   MvPolynomial.coeff_add]
  split_ifs<;>simp
 map_smul' c f:=by
  apply MvPolynomial.ext;intro m
  change (∑k∈(c•f).support.filter (fun k=>muF k<M),
    MvPolynomial.monomial k ((c•f).coeff k)).coeff m =
   (c • ∑k∈f.support.filter (fun k=>muF k<M),
    MvPolynomial.monomial k (f.coeff k)).coeff m
  rw[MvPolynomial.coeff_smul,muh,muh,MvPolynomial.coeff_smul,
   smul_eq_mul,smul_eq_mul]
  split_ifs<;>ring
theorem mug(M:ℕ)(f:mt7 F)(m:Fin 2 →₀ ℕ):
  (muB F M f).coeff m=if muF m<M then f.coeff m else 0:=
 muh F M f m
theorem muC{M:ℕ}{f:mt7 F}{m:Fin 2 →₀ ℕ}{c:F}
  (hf:mt8 F f m c)(hge:M≤ muF m):
  muB F M f=0:=by
 apply MvPolynomial.ext;intro m'
 rw[mug,MvPolynomial.coeff_zero]
 split_ifs with hw
 · by_contra hnz
   have hmem:m'∈f.support:=MvPolynomial.mem_support_iff.mpr hnz
   by_cases heq:m'=m
   · subst heq;omega
   · have hlt:=hf.2.2 m' hmem heq
     rw[muo] at hlt
     rcases hlt with h1 | ⟨h1,_⟩<;>omega
 · rfl
theorem muJ{M:ℕ}{f:mt7 F}{m:Fin 2 →₀ ℕ}{c:F}
  (hf:mt8 F f m c)(hlt:muF m<M):
  mt8 F (muB F M f) m c:=by
 refine⟨hf.1, ?_,fun m' hm' hne=> ?_⟩
 · rw[mug,if_pos hlt,hf.2.1]
 · rw[MvPolynomial.mem_support_iff,mug] at hm'
   split_ifs at hm' with hw
   · exact hf.2.2 m' (MvPolynomial.mem_support_iff.mpr hm') hne
   · exact(hm' rfl).elim
theorem muR{ι:Type*} [Fintype ι]
  (v:ι→mt7 F)(m:ι→(Fin 2 →₀ ℕ))(c:ι→F)
  (hlead:∀i,mt8 F (v i) (m i) (c i))(hinj:Function.Injective m):
  LinearIndependent F v:=by
 classical
 rw[Fintype.linearIndependent_iff]
 intro coeff hsum
 by_contra hne
 push Not at hne
 obtain⟨i₀,hi₀⟩:=hne
 let S:Finset ι:=Finset.univ.filter fun i=>coeff i≠0
 have hSne:S.Nonempty:=⟨i₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi₀⟩⟩
 obtain⟨im,himS,himMin⟩:=Finset.exists_min_image S (fun i=>muj (m i)) hSne
 have him_nz:coeff im≠0:=(Finset.mem_filter.mp himS).2
 have hcoeff:=congrArg (fun p:mt7 F=>p.coeff (m im)) hsum
 rw[MvPolynomial.coeff_zero,MvPolynomial.coeff_sum] at hcoeff
 have hother:∀i∈Finset.univ,i≠im→(coeff i•v i).coeff (m im)=0:=by
  intro i _ hne_i
  rw[MvPolynomial.coeff_smul,smul_eq_mul]
  by_cases hci:coeff i=0
  · rw[hci,zero_mul]
  · have hiS:i∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hci⟩
    have hle:muj (m im)≤ muj (m i):=himMin i hiS
    have hlt:muj (m im)< muj (m i):=
     lt_of_le_of_ne hle (fun heq=>hne_i (hinj (mun heq)).symm)
    have hv0:(v i).coeff (m im)=0:=by
     by_contra hvnz
     have hmem:m im∈(v i).support:=MvPolynomial.mem_support_iff.mpr hvnz
     have hne_m:m im≠m i:=fun heq=>hne_i (hinj heq).symm
     exact not_lt_of_gt hlt ((hlead i).2.2 (m im) hmem hne_m)
    rw[hv0,mul_zero]
 rw[Finset.sum_eq_single im hother (fun h=>(h (Finset.mem_univ _)).elim),
  MvPolynomial.coeff_smul,smul_eq_mul,(hlead im).2.1] at hcoeff
 exact mul_ne_zero him_nz (hlead im).1 hcoeff
theorem muH(q₀ w u:ℕ)(h_var:ℤ)(M:ℕ):
  Module.finrank F (Submodule.map (muB F M) (muO F q₀ w u h_var)) =
   ((muc q₀ w u h_var).filter fun p=>p.1+p.2<M).card:=by
 classical
 set B:=muc q₀ w u h_var
 set I:=muN q₀ w u h_var
 let v:B→mt7 F:=fun p=>mt9 F q₀ w u p.1.1 p.1.2
 let m:B→(Fin 2 →₀ ℕ):=fun p=>mux (p.1.1-p.1.2) p.1.2
 let c:B→F:=fun p=>(-1:F)^(p.1.1-(min p.1.1 (min (w-p.1.1) u)-p.1.2)-p.1.2)
 have hlead:∀p:B,mt8 F (v p) (m p) (c p):=fun p=>by
  have hp:=p.2
  simp only[B,muc,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp
  exact mua F hp.2.1
 have hinj:Function.Injective m:=by
  intro p₁ p₂ heq
  have h1:p₁.1.2=p₂.1.2:=congrArg (fun f:Fin 2 →₀ ℕ=>f 1) heq
  have h0:p₁.1.1-p₁.1.2=p₂.1.1-p₂.1.2:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) heq
  have hp1:=p₁.2;have hp2:=p₂.2
  simp only[B,muc,Finset.mem_filter] at hp1 hp2
  apply Subtype.ext;exact Prod.ext (by omega) h1
 have hli:LinearIndependent F v:=muR F v m c hlead hinj
 have hmem:∀p:B,v p∈muO F q₀ w u h_var:=fun p=>mub F p.2
 let vSub:B→muO F q₀ w u h_var:=fun p=>⟨v p,hmem p⟩
 have hliSub:LinearIndependent F vSub:=hli.of_comp (muO F q₀ w u h_var).subtype
 have hfin:Module.Finite F (muO F q₀ w u h_var):=
  Module.Finite.span_of_finite F (Finset.finite_toSet _)
 have hle_in:Module.finrank F (muO F q₀ w u h_var)≤B.card:=by
  rw[mud]
  exact(finrank_span_le_card _).trans (by simpa using Finset.card_image_le)
 have hge_in:B.card≤Module.finrank F (muO F q₀ w u h_var):=by
  simpa[Fintype.card_coe] using hliSub.fintype_card_le_finrank
 have hspan_eq:Submodule.span F (Set.range v)=muO F q₀ w u h_var:=by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw[Submodule.span_le];rintro _ ⟨p,rfl⟩;exact hmem p
  · rw[finrank_span_eq_card hli,Fintype.card_coe];omega
 rw[←hspan_eq,Submodule.map_span, ←Set.range_comp]
 set B_lt:=B.filter fun p=>p.1+p.2<M
 have hrange_eq:Submodule.span F (Set.range (muB F M ∘ v)) =
   Submodule.span F (Set.range fun p:B_lt=>muB F M (v ⟨p.1,(Finset.mem_filter.mp p.2).1⟩)):=by
  apply le_antisymm
  · rw[Submodule.span_le]
    rintro _ ⟨p,rfl⟩
    by_cases hlt:p.1.1+p.1.2<M
    · exact Submodule.subset_span ⟨⟨p.1,Finset.mem_filter.mpr ⟨p.2,hlt⟩⟩,rfl⟩
    · have hw:muF (m p)=p.1.1+p.1.2:=by
       have hp:=p.2;simp only[B,muc,Finset.mem_filter] at hp
       simp only[m,muG];omega
      change muB F M (v p)∈_
      rw[muC F (hlead p) (by omega)]
      exact Submodule.zero_mem _
  · rw[Submodule.span_le]
    rintro _ ⟨p,rfl⟩
    exact Submodule.subset_span ⟨⟨p.1,(Finset.mem_filter.mp p.2).1⟩,rfl⟩
 rw[hrange_eq]
 have hli_trunc:LinearIndependent F (fun p:B_lt=>muB F M (v ⟨p.1,(Finset.mem_filter.mp p.2).1⟩)):=by
  refine muR F _ (fun p=>m ⟨p.1,(Finset.mem_filter.mp p.2).1⟩)
   (fun p=>c ⟨p.1,(Finset.mem_filter.mp p.2).1⟩) ?_ ?_
  · intro p
    have hp:=Finset.mem_filter.mp p.2
    have hbp:=hp.1;simp only[B,muc,Finset.mem_filter] at hbp
    have hw:muF (m ⟨p.1,hp.1⟩)<M:=by simp only[m,muG];omega
    exact muJ F (hlead ⟨p.1,hp.1⟩) hw
  · intro p₁ p₂ heq
    have hsub:(⟨p₁.1,(Finset.mem_filter.mp p₁.2).1⟩:B)=⟨p₂.1,(Finset.mem_filter.mp p₂.2).1⟩:=
     hinj heq
    exact Subtype.ext (congrArg (fun x:B=>x.1) hsub)
 rw[finrank_span_eq_card hli_trunc,Fintype.card_coe]
private lemma muD(M:ℕ)(f g:mt7 F):
  muB F M (f*g)=muB F M (muB F M f*muB F M g):=by
 apply MvPolynomial.ext;intro m
 rw[mug,mug]
 split_ifs with hw
 · rw[MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
   apply Finset.sum_congr rfl
   rintro ⟨a,b⟩ hab
   rw[Finset.mem_antidiagonal] at hab
   have hwa:muF a+muF b=muF m:=by
    rw[←hab];unfold muF;simp;ring
   have ha:muF a<M:=by omega
   have hb:muF b<M:=by omega
   rw[mug,mug,if_pos ha,if_pos hb]
 · rfl
private lemma muE(M:ℕ)(f:mt7 F):
  muB F M ((∑k∈Finset.range M,(MvPolynomial.X 0-MvPolynomial.X 1:mt7 F)^k) *
   (muZ F*f))=muB F M f:=by
 let t:mt7 F:=MvPolynomial.X 0-MvPolynomial.X 1
 have hY:muZ F=1-t:=by unfold muZ t;ring
 have hgeom:(∑k∈Finset.range M,t^k)*(1-t)=1-t^M:=by
  induction M with
  | zero=>simp
  | succ k ih=>rw[Finset.sum_range_succ,add_mul,ih];ring
 rw[←mul_assoc,hY,hgeom,sub_mul,one_mul,map_sub]
 have hz:muB F M (t^M*f)=0:=by
  apply MvPolynomial.ext;intro m
  rw[mug,MvPolynomial.coeff_zero]
  split_ifs with hw
  · rw[MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    rw[Finset.mem_antidiagonal] at hab
    by_cases ha:(t^M).coeff a=0
    · rw[ha,zero_mul]
    · exfalso
      have hwt_t:∀n (x:Fin 2 →₀ ℕ),(t^n).coeff x≠0→n≤ muF x:=by
       intro n
       induction n with
       | zero=>intro _ _;exact Nat.zero_le _
       | succ n ihn=>
        intro x hx
        rw[pow_succ,MvPolynomial.coeff_mul] at hx
        obtain⟨⟨u,v⟩,huv,hnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hx
        rw[Finset.mem_antidiagonal] at huv
        have hu:=ihn u (left_ne_zero_of_mul hnz)
        have hv:1≤ muF v:=by
         have hvnz:=right_ne_zero_of_mul hnz
         dsimp only[t] at hvnz
         rw[MvPolynomial.coeff_sub,MvPolynomial.coeff_X',MvPolynomial.coeff_X'] at hvnz
         by_cases h0:Finsupp.single (0:Fin 2) 1=v
         · subst h0;simp[muF]
         · by_cases h1:Finsupp.single (1:Fin 2) 1=v
           · subst h1;simp[muF]
           · simp[h0,h1] at hvnz
        have hadd:muF x=muF u+muF v:=by
         rw[←huv];unfold muF;simp;ring
        omega
      have haM:=hwt_t M a ha
      have hadd:muF m=muF a+muF b:=by
       rw[←hab];unfold muF;simp;ring
      omega
  · rfl
 rw[hz,sub_zero]
theorem muI(M d:ℕ)(U:Submodule F (mt7 F)):
  Module.finrank F (Submodule.map (muB F M) (Submodule.map (LinearMap.mulLeft F (muZ F^d)) U)) =
   Module.finrank F (Submodule.map (muB F M) U):=by
 induction d with
 | zero=>
  have h1:LinearMap.mulLeft F (muZ F^0)=LinearMap.id:=by
   ext x;simp
  rw[h1,Submodule.map_id]
 | succ d ih=>
  have hstep:Submodule.map (muB F M) (Submodule.map (LinearMap.mulLeft F (muZ F^(d+1))) U) =
    Submodule.map (muB F M) (Submodule.map (LinearMap.mulLeft F (muZ F))
     (Submodule.map (LinearMap.mulLeft F (muZ F^d)) U)):=by
   rw[←Submodule.map_comp, ←Submodule.map_comp, ←Submodule.map_comp]
   congr 1;apply LinearMap.ext;intro x
   change muB F M (muZ F^(d+1)*x)=muB F M (muZ F*(muZ F^d*x))
   rw[pow_succ];ring_nf
  rw[hstep, ←ih]
  set V:=Submodule.map (LinearMap.mulLeft F (muZ F^d)) U
  let T:mt7 F →ₗ[F] mt7 F:=(muB F M).comp (LinearMap.mulLeft F (muZ F))
  let invP:mt7 F:= ∑k∈Finset.range M,(MvPolynomial.X 0-MvPolynomial.X 1:mt7 F)^k
  let S:mt7 F →ₗ[F] mt7 F:=(muB F M).comp (LinearMap.mulLeft F invP)
  have hmap:Submodule.map (muB F M) (Submodule.map (LinearMap.mulLeft F (muZ F)) V) =
    Submodule.map T (Submodule.map (muB F M) V):=by
   ext y;simp only[Submodule.mem_map,LinearMap.comp_apply,LinearMap.mulLeft_apply,T]
   constructor
   · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
     refine⟨muB F M x,⟨x,hx,rfl⟩, ?_⟩
     rw[muD F M (muZ F) x,
      muD F M (muZ F) (muB F M x)]
     have hidem:muB F M (muB F M x)=muB F M x:=by
      apply MvPolynomial.ext;intro m;rw[mug,mug];split_ifs<;>rfl
     rw[hidem]
   · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
     refine⟨muZ F*x,⟨x,hx,rfl⟩, ?_⟩
     rw[muD F M (muZ F) x,
      muD F M (muZ F) (muB F M x)]
     have hidem:muB F M (muB F M x)=muB F M x:=by
      apply MvPolynomial.ext;intro m;rw[mug,mug];split_ifs<;>rfl
     rw[hidem]
  rw[hmap]
  let W:=Submodule.map (muB F M) V
  have hinjT:Function.Injective (T.domRestrict W):=by
   intro x y hxy
   apply Subtype.ext
   obtain⟨a,_,ha⟩:=x.2
   obtain⟨b,_,hb⟩:=y.2
   have hST (z:mt7 F):S (T (muB F M z))=muB F M z:=by
    change muB F M (invP*muB F M (muZ F*muB F M z))=muB F M z
    have hidem (u:mt7 F):muB F M (muB F M u)=muB F M u:=by
     apply MvPolynomial.ext;intro m;rw[mug,mug];split_ifs<;>rfl
    rw[muD F M invP (muB F M (muZ F*muB F M z)),
     hidem (muZ F*muB F M z), ←muD F M invP (muZ F*muB F M z)]
    have h1:=muE F M (muB F M z)
    simpa[invP,hidem z] using h1
   have h1:=congrArg S hxy
   change S (T x.1)=S (T y.1) at h1
   rw[←ha, ←hb,hST a,hST b] at h1
   exact ha.symm.trans (h1.trans hb)
  have hrangeW:LinearMap.range (T.domRestrict W)=Submodule.map T W:=by
   ext y;simp[W]
  rw[←hrangeW]
  exact(LinearEquiv.ofInjective (T.domRestrict W) hinjT).finrank_eq.symm
end BasisInER
section LocalOrdContact
open Classical
variable(F:Type*)[Field F]
abbrev ftk(F:Type*) [CommRing F]:=MvPolynomial (Fin 3) (Polynomial F)
def ftl(S D w t u:ℕ):Submodule F (ftk F) where
 carrier:={P | ∀e a, ¬ (ftm D w t u e∧a<S)→(P.coeff e).coeff a=0}
 zero_mem':=by intro _ _ _;simp
 add_mem':=by
  intro P Q hP hQ e a hne
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,hP e a hne,hQ e a hne,add_zero]
 smul_mem':=by
  intro c P hP e a hne
  have h1:((c•P).coeff e).coeff a=c*(P.coeff e).coeff a:=by
   simp[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
  rw[h1,hP e a hne,mul_zero]
def ft4:ftk F →ₐ[Polynomial F] ftk F:=
 MvPolynomial.aeval
  ![MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
    MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
    MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0,
   MvPolynomial.X 1,
   MvPolynomial.X 2]
private lemma mui(S:ℕ)(H:ftk F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((∑d∈H.support,MvPolynomial.monomial d
   (∑b∈(H.coeff d).support.filter (· < S),Polynomial.monomial b ((H.coeff d).coeff b))).coeff e).coeff a =
   if a<S then (H.coeff e).coeff a else 0:=by
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 simp_rw [MvPolynomial.coeff_monomial]
 by_cases he:e∈H.support
 · rw[Finset.sum_eq_single e]
   · rw[if_pos rfl,Polynomial.finsetSum_coeff]
     simp_rw [Polynomial.coeff_monomial]
     by_cases ha:a∈(H.coeff e).support.filter (· < S)
     · rw[Finset.sum_eq_single a]
       · simp[(Finset.mem_filter.mp ha).2]
       · intro b _ hba;simp[hba]
       · intro h';exact absurd ha h'
     · rw[Finset.sum_eq_zero]
       · simp only[Finset.mem_filter,Polynomial.mem_support_iff,not_and] at ha
         split_ifs with hlt
         · by_contra hnz;exact ha (Ne.symm hnz) hlt
         · rfl
       · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb);simp[hba]
   · intro d _ hde;simp[hde]
   · intro h';exact absurd he h'
 · rw[Finset.sum_eq_zero]
   · rw[MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero]
     split_ifs<;>rfl
   · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd);simp[hde]
def ft6(S:ℕ):ftk F →ₗ[F] ftk F where
 toFun P:= ∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support.filter (· < S),Polynomial.monomial a ((P.coeff e).coeff a))
 map_add' P Q:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,mui,mui,
   mui,MvPolynomial.coeff_add,Polynomial.coeff_add]
  split_ifs<;>simp
 map_smul' c P:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  change ((∑d∈(c•P).support,MvPolynomial.monomial d
    (∑b∈((c•P).coeff d).support.filter (· < S),Polynomial.monomial b (((c•P).coeff d).coeff b))).coeff e).coeff a =
   ((c • ∑d∈P.support,MvPolynomial.monomial d
    (∑b∈(P.coeff d).support.filter (· < S),Polynomial.monomial b ((P.coeff d).coeff b))).coeff e).coeff a
  rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,mui,mui,
   MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul,smul_eq_mul]
  split_ifs<;>ring
theorem ftP(S:ℕ)(P:ftk F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((ft6 F S P).coeff e).coeff a=if a<S then (P.coeff e).coeff a else 0:=
 mui F S P e a
def ft3(S D w t u:ℕ):ftl F S D w t u →ₗ[F] ftk F:=
 ((ft6 F S).comp ((ft4 F).restrictScalars F).toLinearMap).domRestrict
  (ftl F S D w t u)
private def ftW(e₀ e₁ e₂:ℕ):Fin 3 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![e₀,e₁,e₂]
@[simp] private lemma ftZ (e₀ e₁ e₂:ℕ):ftW e₀ e₁ e₂ 0=e₀:=rfl
@[simp] private lemma ftX (e₀ e₁ e₂:ℕ):ftW e₀ e₁ e₂ 1=e₁:=rfl
@[simp] private lemma ftY (e₀ e₁ e₂:ℕ):ftW e₀ e₁ e₂ 2=e₂:=rfl
private lemma muf(q:ℕ)(v:ℤ)(H:mt7 F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((∑m∈H.support.filter (fun m=>m 0+m 1≤q∧0≤(q:ℤ)+v+muF m),
   MvPolynomial.monomial (ftW (m 1) (q-m 0-m 1) (m 0))
    (Polynomial.monomial ((q:ℤ)+v+muF m).toNat (H.coeff m))).coeff e).coeff a =
   if e 0+e 1+e 2=q∧(a:ℤ)=(q:ℤ)+v+(e 2+2*e 0) then
    H.coeff (mux (e 2) (e 0))
   else 0:=by
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 simp_rw [MvPolynomial.coeff_monomial]
 set m0:=mux (e 2) (e 0)
 by_cases hcond:e 0+e 1+e 2=q∧(a:ℤ)=(q:ℤ)+v+(e 2+2*e 0)
 · rw[if_pos hcond]
   have heq_e:ftW (m0 1) (q-m0 0-m0 1) (m0 0)=e:=by
    ext j;fin_cases j<;>simp[m0]<;>omega
   have heq_a:((q:ℤ)+v+muF m0).toNat=a:=by
    have:muF m0=e 2+2*e 0:=by simp[muF,m0]
    omega
   by_cases hm0:m0∈H.support.filter (fun m=>m 0+m 1≤q∧0≤(q:ℤ)+v+muF m)
   · rw[Finset.sum_eq_single m0]
     · rw[if_pos heq_e,Polynomial.coeff_monomial,Finsupp.single_apply,if_pos heq_a]
     · intro m _ hmne
       by_cases hjm:ftW (m 1) (q-m 0-m 1) (m 0)=e
       · exfalso;apply hmne;ext j
         have h0:m 0=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hjm
         have h1:m 1=e 0:=congrArg (fun x:Fin 3 →₀ ℕ=>x 0) hjm
         fin_cases j<;>simp[m0,h0,h1]
       · rw[if_neg hjm,Polynomial.coeff_zero]
     · intro h';exact absurd hm0 h'
   · rw[Finset.sum_eq_zero]
     · simp only[Finset.mem_filter,MvPolynomial.mem_support_iff,not_and] at hm0
       by_contra hnz
       exact hm0 (Ne.symm hnz) (by simp[m0];omega) (by simp[muF,m0];omega)
     · intro m hm
       by_cases hjm:ftW (m 1) (q-m 0-m 1) (m 0)=e
       · exfalso;apply hm0
         have hm_eq:m=m0:=by
          ext j
          have h0:m 0=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hjm
          have h1:m 1=e 0:=congrArg (fun x:Fin 3 →₀ ℕ=>x 0) hjm
          fin_cases j<;>simp[m0,h0,h1]
         rwa[←hm_eq]
       · rw[if_neg hjm,Polynomial.coeff_zero]
 · rw[if_neg hcond]
   apply Finset.sum_eq_zero
   intro m hm
   have hmf:=(Finset.mem_filter.mp hm).2
   by_cases hjm:ftW (m 1) (q-m 0-m 1) (m 0)=e
   · rw[if_pos hjm,Polynomial.coeff_monomial,Finsupp.single_apply]
     have h0:m 0=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hjm
     have h1:m 1=e 0:=congrArg (fun x:Fin 3 →₀ ℕ=>x 0) hjm
     have h2:q-m 0-m 1=e 1:=congrArg (fun x:Fin 3 →₀ ℕ=>x 1) hjm
     have ha_ne:((q:ℤ)+v+muF m).toNat≠a:=by
      intro hae;apply hcond;refine⟨by omega, ?_⟩
      have hwm:muF m=e 2+2*e 0:=by unfold muF;omega
      omega
     rw[if_neg ha_ne]
   · rw[if_neg hjm,Polynomial.coeff_zero]
private def muA(q:ℕ)(v:ℤ):mt7 F →ₗ[F] ftk F where
 toFun f:= ∑m∈f.support.filter (fun m=>m 0+m 1≤q∧0≤(q:ℤ)+v+muF m),
  MvPolynomial.monomial (ftW (m 1) (q-m 0-m 1) (m 0))
   (Polynomial.monomial ((q:ℤ)+v+muF m).toNat (f.coeff m))
 map_add' f g:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,muf,muf,
   muf,MvPolynomial.coeff_add]
  split_ifs<;>simp
 map_smul' c f:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  change ((∑m∈(c•f).support.filter (fun m=>m 0+m 1≤q∧0≤(q:ℤ)+v+muF m),
    MvPolynomial.monomial (ftW (m 1) (q-m 0-m 1) (m 0))
     (Polynomial.monomial ((q:ℤ)+v+muF m).toNat ((c•f).coeff m))).coeff e).coeff a =
   ((c • ∑m∈f.support.filter (fun m=>m 0+m 1≤q∧0≤(q:ℤ)+v+muF m),
    MvPolynomial.monomial (ftW (m 1) (q-m 0-m 1) (m 0))
     (Polynomial.monomial ((q:ℤ)+v+muF m).toNat (f.coeff m))).coeff e).coeff a
  rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,muf,muf,
   MvPolynomial.coeff_smul,smul_eq_mul,smul_eq_mul]
  split_ifs<;>ring
private lemma mue(q:ℕ)(v:ℤ)(f:mt7 F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((muA F q v f).coeff e).coeff a =
   if e 0+e 1+e 2=q∧(a:ℤ)=(q:ℤ)+v+(e 2+2*e 0) then
    f.coeff (mux (e 2) (e 0))
   else 0:=
 muf F q v f e a
private theorem muS{S q j i a:ℕ}{v:ℤ}
  (hj:j≤q)(hi:i≤j)(hv:(a:ℤ)=v+(j+i:ℕ)):
  ft6 F S (ft4 F (MvPolynomial.monomial (ftW (q-j) (j-i) i)
   (Polynomial.monomial a (1:F)))) =
   muA F q v (muB F ((S:ℤ)-q-v).toNat (muZ F^(q-j)*MvPolynomial.X 0^i)):=by
 have hL:ft4 F (MvPolynomial.monomial (ftW (q-j) (j-i) i)
   (Polynomial.monomial a (1:F))) =
   MvPolynomial.C (Polynomial.monomial a (1:F)) *
    (MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
     MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
     MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0)^(q-j) *
    MvPolynomial.X 1^(j-i)*MvPolynomial.X 2^i:=by
  rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro k;simp),
   Fin.prod_univ_three]
  simp only[ft4,ftZ,ftX,ftY,
   Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
   Matrix.tail_cons,MvPolynomial.aeval_C,MvPolynomial.aeval_X,map_mul,map_pow,
   Algebra.algebraMap_eq_smul_one,MvPolynomial.smul_eq_C_mul,mul_one]
  ring
 have hYpow:∀k:ℕ,
   (MvPolynomial.C (Polynomial.X:Polynomial F)*MvPolynomial.X 1 -
    MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
    MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0:ftk F)^k =
   ∑m∈(muZ F^k).support,
    MvPolynomial.monomial (ftW (m 1) (k-m 0-m 1) (m 0))
     (Polynomial.monomial (k+muF m) ((muZ F^k).coeff m)):=by
  intro k
  induction k with
  | zero=>
   simp only[pow_zero,MvPolynomial.support_one,Finset.sum_singleton,MvPolynomial.coeff_one,
    ite_true,Finsupp.coe_zero,Pi.zero_apply,Nat.sub_zero,muF,mul_zero,add_zero]
   have h0:ftW 0 0 0=0:=by ext s;fin_cases s<;>simp[ftW]
   rw[h0,Polynomial.monomial_zero_left,MvPolynomial.monomial_zero',Polynomial.C_1,map_one]
  | succ k ih=>
   rw[pow_succ,ih]
   set P1:ftk F:=
    MvPolynomial.C (Polynomial.X:Polynomial F)*MvPolynomial.X 1 -
    MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
    MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0
   have hP1:P1=MvPolynomial.monomial (ftW 0 1 0) (Polynomial.monomial 1 (1:F)) -
     MvPolynomial.monomial (ftW 0 0 1) (Polynomial.monomial 2 (1:F)) +
     MvPolynomial.monomial (ftW 1 0 0) (Polynomial.monomial 3 (1:F)):=by
    have hm010:ftW 0 1 0=Finsupp.single (1:Fin 3) 1:=by ext s;fin_cases s<;>simp
    have hm001:ftW 0 0 1=Finsupp.single (2:Fin 3) 1:=by ext s;fin_cases s<;>simp
    have hm100:ftW 1 0 0=Finsupp.single (0:Fin 3) 1:=by ext s;fin_cases s<;>simp
    simp only[P1,hm010,hm001,hm100,Polynomial.monomial_one_right_eq_X_pow,
     pow_one,MvPolynomial.X,MvPolynomial.C_mul_monomial,mul_one]
   have hsupp_le:∀n (m:Fin 2 →₀ ℕ),m∈(muZ F^n).support→m 0+m 1≤n:=by
    intro n
    induction n with
    | zero=>
     intro m hm;rw[pow_zero,MvPolynomial.support_one,Finset.mem_singleton] at hm
     subst hm;simp
    | succ n ihn=>
     intro m hm
     rw[pow_succ,MvPolynomial.mem_support_iff,MvPolynomial.coeff_mul] at hm
     obtain⟨⟨u,v⟩,huv,hnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hm
     rw[Finset.mem_antidiagonal] at huv
     have hu:=ihn u (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz))
     have hv:v 0+v 1≤1:=by
      have hvnz:=right_ne_zero_of_mul hnz
      unfold muZ at hvnz
      rw[MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_one,
       MvPolynomial.coeff_X',MvPolynomial.coeff_X'] at hvnz
      by_cases h0:(0:Fin 2 →₀ ℕ)=v
      · subst h0;simp
      · by_cases h1:Finsupp.single (0:Fin 2) 1=v
        · subst h1;simp
        · by_cases h2:Finsupp.single (1:Fin 2) 1=v
          · subst h2;simp
          · simp[h0,h1,h2] at hvnz
     rw[←huv];simp;omega
   have hsum_c:∀n (f:mt7 F),(∀m∈f.support,m 0+m 1≤n) →
     ∀e d,((∑m∈f.support,MvPolynomial.monomial (ftW (m 1) (n-m 0-m 1) (m 0))
      (Polynomial.monomial (n+muF m) (f.coeff m))).coeff e).coeff d =
      if e 0+e 1+e 2=n∧d=n+(e 2+2*e 0) then f.coeff (mux (e 2) (e 0)) else 0:=by
    intro n f hf e d
    have:=mue F n 0 f e d
    have hfilt:f.support.filter (fun m=>m 0+m 1≤n∧0≤(n:ℤ)+0+muF m)=f.support:=by
     ext m;simp only[Finset.mem_filter,and_iff_left_iff_imp]
     intro hm;exact⟨hf m hm,by positivity⟩
    have heq_f:muA F n 0 f= ∑m∈f.support,
      MvPolynomial.monomial (ftW (m 1) (n-m 0-m 1) (m 0))
       (Polynomial.monomial (n+muF m) (f.coeff m)):=by
     change ∑m∈f.support.filter (fun m=>m 0+m 1≤n∧0≤(n:ℤ)+0+muF m),_=_
     rw[hfilt]
     refine Finset.sum_congr rfl fun m _=> ?_
     congr 2
    rw[←heq_f,this]
    by_cases h1:e 0+e 1+e 2=n∧d=n+(e 2+2*e 0)
    · rw[if_pos h1,if_pos ⟨h1.1,by omega⟩]
    · rw[if_neg h1,if_neg (fun h2=>h1 ⟨h2.1,by omega⟩)]
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro d
   rw[hsum_c (k+1) (muZ F^(k+1)) (hsupp_le (k+1)) e d]
   rw[hP1,mul_add,mul_sub,MvPolynomial.coeff_add,MvPolynomial.coeff_sub,
    Polynomial.coeff_add,Polynomial.coeff_sub]
   have hshift (s:Fin 3 →₀ ℕ) (w0:ℕ) (H:ftk F):
     ((H*MvPolynomial.monomial s (Polynomial.monomial w0 (1:F))).coeff e).coeff d =
      if s≤e∧w0≤d then (H.coeff (e-s)).coeff (d-w0) else 0:=by
    rw[MvPolynomial.coeff_mul]
    by_cases hle:s≤e
    · rw[Finset.sum_eq_single (e-s,s)]
      · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.monomial_one_right_eq_X_pow,
         Polynomial.coeff_mul_X_pow']
        by_cases hd:w0≤d
        · rw[if_pos hd,if_pos ⟨hle,hd⟩]
        · rw[if_neg hd,if_neg (fun h=>hd h.2)]
      · rintro ⟨u,v'⟩ huv hne
        rw[MvPolynomial.coeff_monomial]
        split_ifs with hvs
        · exfalso;subst hvs;apply hne;exact Prod.ext (by
           rw[Finset.mem_antidiagonal] at huv;rw[←huv];exact(add_tsub_cancel_right u s).symm) rfl
        · rw[mul_zero]
      · intro hnot;exfalso;apply hnot
        rw[Finset.mem_antidiagonal];exact tsub_add_cancel_of_le hle
    · rw[Finset.sum_eq_zero]
      · simp[hle]
      · rintro ⟨u,v'⟩ huv
        rw[MvPolynomial.coeff_monomial]
        split_ifs with hvs
        · exfalso;subst hvs;apply hle
          rw[Finset.mem_antidiagonal] at huv;rw[←huv];exact le_add_self
        · rw[mul_zero]
   rw[hshift,hshift,hshift]
   have hS:=hsum_c k (muZ F^k) (hsupp_le k)
   rw[hS,hS,hS]
   have hpoly:(muZ F^(k+1)).coeff (mux (e 2) (e 0)) =
     (muZ F^k).coeff (mux (e 2) (e 0)) -
     (if 1≤e 2 then (muZ F^k).coeff (mux (e 2-1) (e 0)) else 0) +
     (if 1≤e 0 then (muZ F^k).coeff (mux (e 2) (e 0-1)) else 0):=by
    rw[pow_succ,muZ,mul_add,mul_sub,mul_one,MvPolynomial.coeff_add,MvPolynomial.coeff_sub]
    have hX0c (f:mt7 F) (m:Fin 2 →₀ ℕ):
      (f*MvPolynomial.X 0).coeff m=if 1≤ m 0 then f.coeff (m-Finsupp.single 0 1) else 0:=by
     rw[MvPolynomial.X,MvPolynomial.coeff_mul_monomial']
     have hle:Finsupp.single (0:Fin 2) 1≤ m↔1≤ m 0:=by
      constructor
      · intro h;simpa using h 0
      · intro h j;fin_cases j<;>simp[h]
     by_cases h1:1≤ m 0
     · rw[if_pos (hle.mpr h1),if_pos h1,mul_one]
     · rw[if_neg (mt hle.mp h1),if_neg h1]
    have hX1c (f:mt7 F) (m:Fin 2 →₀ ℕ):
      (f*MvPolynomial.X 1).coeff m=if 1≤ m 1 then f.coeff (m-Finsupp.single 1 1) else 0:=by
     rw[MvPolynomial.X,MvPolynomial.coeff_mul_monomial']
     have hle:Finsupp.single (1:Fin 2) 1≤ m↔1≤ m 1:=by
      constructor
      · intro h;simpa using h 1
      · intro h j;fin_cases j<;>simp[h]
     by_cases h1:1≤ m 1
     · rw[if_pos (hle.mpr h1),if_pos h1,mul_one]
     · rw[if_neg (mt hle.mp h1),if_neg h1]
    rw[hX0c,hX1c]
    have hs0:mux (e 2) (e 0)-Finsupp.single 0 1=mux (e 2-1) (e 0):=by
     ext j;fin_cases j<;>simp
    have hs1:mux (e 2) (e 0)-Finsupp.single 1 1=mux (e 2) (e 0-1):=by
     ext j;fin_cases j<;>simp
    simp only[muz,muy,hs0,hs1]
   have hj010:ftW 0 1 0≤e↔1≤e 1:=by
    constructor
    · intro h;simpa[ftW] using h 1
    · intro h s;fin_cases s<;>simp[ftW,h]
   have hj001:ftW 0 0 1≤e↔1≤e 2:=by
    constructor
    · intro h;simpa[ftW] using h 2
    · intro h s;fin_cases s<;>simp[ftW,h]
   have hj100:ftW 1 0 0≤e↔1≤e 0:=by
    constructor
    · intro h;simpa[ftW] using h 0
    · intro h s;fin_cases s<;>simp[ftW,h]
   have he010:∀s,(e-ftW 0 1 0) s= ![e 0,e 1-1,e 2] s:=by
    intro s;fin_cases s<;>simp[ftW]
   have he001:∀s,(e-ftW 0 0 1) s= ![e 0,e 1,e 2-1] s:=by
    intro s;fin_cases s<;>simp[ftW]
   have he100:∀s,(e-ftW 1 0 0) s= ![e 0-1,e 1,e 2] s:=by
    intro s;fin_cases s<;>simp[ftW]
   simp only[hj010,hj001,hj100,he010,he001,he100,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
   by_cases hcond:e 0+e 1+e 2=k+1∧d=k+1+(e 2+2*e 0)
   · rw[if_pos hcond,hpoly]
     have ht1:(if 1≤e 1∧1≤d then
       if e 0+(e 1-1)+e 2=k∧d-1=k+(e 2+2*e 0) then
        (muZ F^k).coeff (mux (e 2) (e 0)) else 0 else 0) =
       (muZ F^k).coeff (mux (e 2) (e 0)):=by
      by_cases h1:1≤e 1
      · rw[if_pos ⟨h1,by omega⟩,if_pos ⟨by omega,by omega⟩]
      · rw[if_neg (by omega)]
        symm;by_contra hnz
        have hle:=hsupp_le k (mux (e 2) (e 0)) (MvPolynomial.mem_support_iff.mpr hnz)
        simp at hle;omega
     have ht2:(if 1≤e 2∧2≤d then
       if e 0+e 1+(e 2-1)=k∧d-2=k+(e 2-1+2*e 0) then
        (muZ F^k).coeff (mux (e 2-1) (e 0)) else 0 else 0) =
       if 1≤e 2 then (muZ F^k).coeff (mux (e 2-1) (e 0)) else 0:=by
      by_cases h2:1≤e 2
      · rw[if_pos ⟨h2,by omega⟩,if_pos ⟨by omega,by omega⟩,if_pos h2]
      · rw[if_neg (by omega),if_neg h2]
     have ht3:(if 1≤e 0∧3≤d then
       if e 0-1+e 1+e 2=k∧d-3=k+(e 2+2*(e 0-1)) then
        (muZ F^k).coeff (mux (e 2) (e 0-1)) else 0 else 0) =
       if 1≤e 0 then (muZ F^k).coeff (mux (e 2) (e 0-1)) else 0:=by
      by_cases h0:1≤e 0
      · rw[if_pos ⟨h0,by omega⟩,if_pos ⟨by omega,by omega⟩,if_pos h0]
      · rw[if_neg (by omega),if_neg h0]
     rw[ht1,ht2,ht3]
   · rw[if_neg hcond]
     have h1:(if 1≤e 1∧1≤d then
       if e 0+(e 1-1)+e 2=k∧d-1=k+(e 2+2*e 0) then
        (muZ F^k).coeff (mux (e 2) (e 0)) else 0 else 0)=0:=by
      split_ifs with ha hb
      · exfalso;apply hcond;omega
      · rfl
      · rfl
     have h2:(if 1≤e 2∧2≤d then
       if e 0+e 1+(e 2-1)=k∧d-2=k+(e 2-1+2*e 0) then
        (muZ F^k).coeff (mux (e 2-1) (e 0)) else 0 else 0)=0:=by
      split_ifs with ha hb
      · exfalso;apply hcond;omega
      · rfl
      · rfl
     have h3:(if 1≤e 0∧3≤d then
       if e 0-1+e 1+e 2=k∧d-3=k+(e 2+2*(e 0-1)) then
        (muZ F^k).coeff (mux (e 2) (e 0-1)) else 0 else 0)=0:=by
      split_ifs with ha hb
      · exfalso;apply hcond;omega
      · rfl
      · rfl
     rw[h1,h2,h3,sub_zero,add_zero]
 apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro d
 rw[ftP,mue,mug,hL,hYpow (q-j)]
 have hmul_sum:(MvPolynomial.C (Polynomial.monomial a (1:F)) *
   (∑m∈(muZ F^(q-j)).support,
    MvPolynomial.monomial (ftW (m 1) (q-j-m 0-m 1) (m 0))
     (Polynomial.monomial (q-j+muF m) ((muZ F^(q-j)).coeff m))) *
   MvPolynomial.X 1^(j-i)*MvPolynomial.X 2^i) =
   ∑m∈(muZ F^(q-j)).support,
    MvPolynomial.monomial (ftW (m 1) (q-j-m 0-m 1+(j-i)) (m 0+i))
     (Polynomial.monomial (a+(q-j+muF m)) ((muZ F^(q-j)).coeff m)):=by
  rw[Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _=> ?_
  rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
   MvPolynomial.C_mul_monomial,MvPolynomial.monomial_mul_monomial,
   MvPolynomial.monomial_mul_monomial,Polynomial.monomial_mul_monomial,
   one_mul,mul_one,mul_one]
  apply congrArg (fun d=>MvPolynomial.monomial d _)
  ext s;fin_cases s<;>simp
 rw[hmul_sum,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 simp_rw [MvPolynomial.coeff_monomial]
 have hsupp_le:∀m∈(muZ F^(q-j)).support,m 0+m 1≤q-j:=by
  intro m hm
  have hstep:∀n (x:Fin 2 →₀ ℕ),x∈(muZ F^n).support→x 0+x 1≤n:=by
   intro n;induction n with
   | zero=>
    intro x hx;rw[pow_zero,MvPolynomial.support_one,Finset.mem_singleton] at hx
    subst hx;simp
   | succ n ihn=>
    intro x hx;rw[pow_succ,MvPolynomial.mem_support_iff,MvPolynomial.coeff_mul] at hx
    obtain⟨⟨u,v⟩,huv,hnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hx
    rw[Finset.mem_antidiagonal] at huv
    have hu:=ihn u (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz))
    have hv:v 0+v 1≤1:=by
     have hvnz:=right_ne_zero_of_mul hnz
     unfold muZ at hvnz
     rw[MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_one,
      MvPolynomial.coeff_X',MvPolynomial.coeff_X'] at hvnz
     by_cases h0:(0:Fin 2 →₀ ℕ)=v
     · subst h0;simp
     · by_cases h1:Finsupp.single (0:Fin 2) 1=v
       · subst h1;simp
       · by_cases h2:Finsupp.single (1:Fin 2) 1=v
         · subst h2;simp
         · simp[h0,h1,h2] at hvnz
    rw[←huv];simp;omega
  exact hstep (q-j) m hm
 have hmulX:(muZ F^(q-j)*MvPolynomial.X 0^i).coeff (mux (e 2) (e 0)) =
   if i≤e 2 then (muZ F^(q-j)).coeff (mux (e 2-i) (e 0)) else 0:=by
  rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_mul_monomial']
  have hle:Finsupp.single (0:Fin 2) i≤ mux (e 2) (e 0)↔i≤e 2:=by
   constructor
   · intro h;simpa[mux] using h 0
   · intro h s;fin_cases s<;>simp[mux,h]
  have hsub:mux (e 2) (e 0)-Finsupp.single (0:Fin 2) i=mux (e 2-i) (e 0):=by
   ext s;fin_cases s<;>simp[mux]
  by_cases h1:i≤e 2
  · rw[if_pos (hle.mpr h1),if_pos h1,hsub,mul_one]
  · rw[if_neg (mt hle.mp h1),if_neg h1]
 rw[hmulX]
 by_cases hcond:e 0+e 1+e 2=q∧(d:ℤ)=(q:ℤ)+v+(e 2+2*e 0)
 · rw[if_pos hcond]
   by_cases hdS:d<S
   · have hwlt:muF (mux (e 2) (e 0))<((S:ℤ)-q-v).toNat:=by
      rw[muG];omega
     rw[if_pos hdS,if_pos hwlt]
     by_cases hi2:i≤e 2
     · rw[if_pos hi2]
       set m0:=mux (e 2-i) (e 0)
       by_cases hm0:m0∈(muZ F^(q-j)).support
       · have hle0:=hsupp_le m0 hm0
         have heq_e:ftW (m0 1) (q-j-m0 0-m0 1+(j-i)) (m0 0+i)=e:=by
          ext s;fin_cases s<;>simp[m0] at hle0 ⊢<;>omega
         have heq_d:a+(q-j+muF m0)=d:=by
          have:muF m0=(e 2-i)+2*e 0:=by simp[muF,m0]
          omega
         rw[Finset.sum_eq_single m0]
         · rw[if_pos heq_e,Polynomial.coeff_monomial,Finsupp.single_apply,if_pos heq_d]
         · intro m _ hne
           by_cases hje:ftW (m 1) (q-j-m 0-m 1+(j-i)) (m 0+i)=e
           · exfalso;apply hne
             have h0:m 0+i=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hje
             have h1:m 1=e 0:=congrArg (fun x:Fin 3 →₀ ℕ=>x 0) hje
             ext s;fin_cases s<;>simp[m0]<;>omega
           · rw[if_neg hje,Polynomial.coeff_zero]
         · intro h';exact absurd hm0 h'
       · rw[MvPolynomial.notMem_support_iff.mp hm0]
         apply Finset.sum_eq_zero;intro m hm
         by_cases hje:ftW (m 1) (q-j-m 0-m 1+(j-i)) (m 0+i)=e
         · exfalso;apply hm0
           have h0:m 0+i=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hje
           have h1:m 1=e 0:=congrArg (fun x:Fin 3 →₀ ℕ=>x 0) hje
           have hmeq:m=m0:=by ext s;fin_cases s<;>simp[m0]<;>omega
           rwa[←hmeq]
         · rw[if_neg hje,Polynomial.coeff_zero]
     · rw[if_neg hi2]
       apply Finset.sum_eq_zero;intro m _
       by_cases hje:ftW (m 1) (q-j-m 0-m 1+(j-i)) (m 0+i)=e
       · exfalso;apply hi2
         have h0:m 0+i=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hje
         omega
       · rw[if_neg hje,Polynomial.coeff_zero]
   · have hwnot:¬ muF (mux (e 2) (e 0))<((S:ℤ)-q-v).toNat:=by
      rw[muG];omega
     rw[if_neg hdS,if_neg hwnot]
 · rw[if_neg hcond]
   split_ifs with hdS
   · apply Finset.sum_eq_zero;intro m hm
     have hle:=hsupp_le m hm
     by_cases hje:ftW (m 1) (q-j-m 0-m 1+(j-i)) (m 0+i)=e
     · rw[if_pos hje,Polynomial.coeff_monomial,Finsupp.single_apply]
       have h0:m 0+i=e 2:=congrArg (fun x:Fin 3 →₀ ℕ=>x 2) hje
       have h1:m 1=e 0:=congrArg (fun x:Fin 3 →₀ ℕ=>x 0) hje
       have h2:q-j-m 0-m 1+(j-i)=e 1:=congrArg (fun x:Fin 3 →₀ ℕ=>x 1) hje
       have hdne:a+(q-j+muF m)≠d:=by
        intro hde;apply hcond;refine⟨by omega, ?_⟩
        have:muF m=m 0+2*m 1:=rfl
        omega
       rw[if_neg hdne]
     · rw[if_neg hje,Polynomial.coeff_zero]
   · rfl
set_option maxSynthPendingDepth 16 in
theorem ftw(S D w t u:ℕ):
  Module.finrank F (LinearMap.range (ft3 F S D w t u))=ftx S D w t u:=by
 classical
 let BlockIdx:={p:ℕ×ℤ // p.1≤D∧ -(w:ℤ)≤p.2∧p.2<S}
 let finIdx:Finset (ℕ×ℤ):=
  (Finset.range (D+1)) ×ˢ ((Finset.range (w+S)).image fun k:ℕ=>(k:ℤ)-w)
 have hmemIdx (q:ℕ) (v:ℤ):(q,v)∈finIdx↔q≤D∧ -(w:ℤ)≤v∧v<S:=by
  simp only[finIdx,Finset.mem_product,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨hq,k,hk,rfl⟩;omega
  · rintro ⟨hq,hlo,hhi⟩
    refine⟨by omega,(v+w).toNat,by omega,by omega⟩
 let Im (p:ℕ×ℤ):Submodule F (ftk F):=
  Submodule.span F
   ((((Finset.range (min p.1 t+1)) ×ˢ (Finset.range (u+1))).filter
    (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧0≤p.2+(ji.1+ji.2:ℕ) ∧
     p.2+(ji.1+ji.2:ℕ)<S)).image fun ji=>
    ft6 F S (ft4 F (MvPolynomial.monomial (ftW (p.1-ji.1) (ji.1-ji.2) ji.2)
     (Polynomial.monomial (p.2+(ji.1+ji.2:ℕ)).toNat (1:F)))))
 have hrange_eq:LinearMap.range (ft3 F S D w t u)= ⨆ p∈finIdx,Im p:=by
  apply le_antisymm
  · rintro _ ⟨⟨P,hP⟩,rfl⟩
    have hPsum:P= ∑e∈P.support, ∑a∈(P.coeff e).support,
      ((P.coeff e).coeff a)•MvPolynomial.monomial e (Polynomial.monomial a (1:F)):=by
     apply MvPolynomial.ext;intro e
     rw[MvPolynomial.coeff_sum]
     by_cases he:e∈P.support
     · rw[Finset.sum_eq_single e]
       · rw[MvPolynomial.coeff_sum]
         apply Polynomial.ext;intro a
         rw[Polynomial.finsetSum_coeff]
         by_cases ha:a∈(P.coeff e).support
         · rw[Finset.sum_eq_single a]
           · simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,Polynomial.coeff_smul]
           · intro b _ hba
             simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,Polynomial.coeff_smul,
              Polynomial.coeff_monomial,hba]
           · intro h';exact absurd ha h'
         · rw[Finset.sum_eq_zero]
           · exact Polynomial.notMem_support_iff.mp ha
           · intro b hb
             have hba:b≠a:=fun h=>ha (h ▸ hb)
             simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,Polynomial.coeff_smul,
              Polynomial.coeff_monomial,hba]
       · intro d _ hde
         rw[MvPolynomial.coeff_sum]
         exact Finset.sum_eq_zero fun b _=>by
          simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hde]
       · intro h';exact absurd he h'
     · rw[Finset.sum_eq_zero]
       · exact MvPolynomial.notMem_support_iff.mp he
       · intro d hd
         have hde:d≠e:=fun h=>he (h ▸ hd)
         rw[MvPolynomial.coeff_sum]
         exact Finset.sum_eq_zero fun b _=>by
          simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hde]
    let shearF:ftk F →ₗ[F] ftk F:=((ft4 F).restrictScalars F).toLinearMap
    change ft6 F S (shearF P)∈_
    rw[hPsum,map_sum,map_sum]
    refine Submodule.sum_mem _ fun e he=> ?_
    rw[map_sum,map_sum]
    refine Submodule.sum_mem _ fun a ha=> ?_
    have hnz:(P.coeff e).coeff a≠0:=Polynomial.mem_support_iff.mp ha
    have htri:ftm D w t u e∧a<S:=by
     by_contra hnot;exact hnz (hP e a hnot)
    rw[map_smul,map_smul]
    refine Submodule.smul_mem _ _ ?_
    let q:=e 0+e 1+e 2
    let j:=e 1+e 2
    let i:=e 2
    let v:ℤ:=(a:ℤ)-(j+i:ℕ)
    have htri1:=htri.1
    unfold ftm at htri1
    have hp:(q,v)∈finIdx:=(hmemIdx q v).mpr ⟨htri1.1,by dsimp only[j,i,v];omega,by dsimp only[j,i,v];omega⟩
    refine Submodule.mem_iSup_of_mem (q,v) (Submodule.mem_iSup_of_mem hp ?_)
    have he_eq:e=ftW (q-j) (j-i) i:=by
     ext s;fin_cases s<;>simp[q,j,i]<;>omega
    have ha_eq:a=(v+(j+i:ℕ)).toNat:=by dsimp only[j,i,v];omega
    rw[he_eq,ha_eq]
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨(j,i),by
     simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range]
     dsimp only[q,j,i,v]
     refine⟨⟨by omega,by omega⟩,by omega,by omega,by omega,by omega⟩,rfl⟩)
  · refine iSup₂_le fun p hp=> ?_
    rw[hmemIdx] at hp
    rw[Submodule.span_le]
    rintro _ hx
    rw[Finset.mem_coe,Finset.mem_image] at hx
    obtain⟨⟨j,i⟩,hji,rfl⟩:=hx
    simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
    let mon:ftk F:=MvPolynomial.monomial (ftW (p.1-j) (j-i) i)
     (Polynomial.monomial (p.2+(j+i:ℕ)).toNat (1:F))
    have hmem:mon∈ftl F S D w t u:=by
     intro e a hnot
     by_cases he:ftW (p.1-j) (j-i) i=e
     · subst he
       dsimp only[mon]
       rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.coeff_monomial,Finsupp.single_apply]
       split_ifs with ha
       · exfalso;apply hnot
         rcases hji with ⟨⟨h1,h2⟩,h3,h4,h5,h6⟩
         refine⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
         · simp only[ftZ,ftX,ftY];omega
         · simp only[ftX,ftY];omega
         · simp only[ftY];omega
         · simp only[ftX,ftY];omega
         · rw[←ha];omega
       · rfl
     · rw[MvPolynomial.coeff_monomial,if_neg he,Polynomial.coeff_zero]
    exact⟨⟨mon,hmem⟩,rfl⟩
 have hIm_supp (p:ℕ×ℤ) (H:ftk F) (hH:H∈Im p) (e:Fin 3 →₀ ℕ) (d:ℕ)
   (hnz:(H.coeff e).coeff d≠0):
   e 0+e 1+e 2=p.1∧(d:ℤ)=(p.1:ℤ)+p.2+(e 2+2*e 0):=by
  refine Submodule.span_induction (p:=fun P' _=>(P'.coeff e).coeff d≠0 →
   e 0+e 1+e 2=p.1∧(d:ℤ)=(p.1:ℤ)+p.2+(e 2+2*e 0)) ?_ ?_ ?_ ?_ hH hnz
  · rintro _ hx hnz'
    rw[Finset.mem_coe,Finset.mem_image] at hx
    obtain⟨⟨j,i⟩,hji,rfl⟩:=hx
    simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
    rw[muS F (by omega) hji.2.1 (Int.toNat_of_nonneg hji.2.2.2.1),
     mue] at hnz'
    split_ifs at hnz' with hc
    · exact hc
    · exact(hnz' rfl).elim
  · intro h;simp at h
  · intro P₁ P₂ _ _ hX hY hXY
    rw[MvPolynomial.coeff_add,Polynomial.coeff_add] at hXY
    by_cases h1:(P₁.coeff e).coeff d≠0
    · exact hX h1
    · push Not at h1;rw[h1,zero_add] at hXY;exact hY hXY
  · intro c P₁ _ hX hcX
    rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul] at hcX
    exact hX (right_ne_zero_of_mul hcX)
 have k5r:iSupIndep (fun p:finIdx=>Im p.1):=by
  rw[iSupIndep_def]
  intro p
  rw[Submodule.disjoint_def]
  intro H hHp hHrest
  by_contra hH0
  have hex:∃e d,(H.coeff e).coeff d≠0:=by
   by_contra hall;push Not at hall;apply hH0
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro d;exact hall e d
  obtain⟨e,d,hnz⟩:=hex
  have h1:=hIm_supp p.1 H hHp e d hnz
  have hrest_zero:∀P'∈(⨆ (q:finIdx) (_:q≠p),Im q.1),(P'.coeff e).coeff d=0:=by
   intro P' hP'
   have hle:(⨆ (q:finIdx) (_:q≠p),Im q.1) ≤
     { carrier:={Q' | (Q'.coeff e).coeff d=0}
       zero_mem':=by simp
       add_mem':=fun {a b} ha hb=>by
        change ((a+b).coeff e).coeff d=0
        rw[MvPolynomial.coeff_add,Polynomial.coeff_add,ha,hb,add_zero]
       smul_mem':=fun c {a} ha=>by
        change ((c•a).coeff e).coeff d=0
        rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul,ha,mul_zero] }:=by
    refine iSup₂_le fun q hqp=>fun Q' hQ'=> ?_
    by_contra hYnz
    have h2:=hIm_supp q.1 Q' hQ' e d hYnz
    apply hqp;apply Subtype.ext;exact Prod.ext (h2.1.symm.trans h1.1) (by have hq1:=h2.1.symm.trans h1.1;omega)
   exact hle hP'
  exact hnz (hrest_zero H hHrest)
 have hIm_finrank (p:ℕ×ℤ) (hp:p∈finIdx):
   Module.finrank F (Im p) =
    ((muc (min p.1 t) w u (-p.2)).filter
     fun x=>x.1+x.2<((S:ℤ)-p.1-p.2).toNat).card:=by
  rw[hmemIdx] at hp
  set q:=p.1;set v:=p.2
  set q₀:=min q t
  set M:=((S:ℤ)-q-v).toNat
  let V_big:Submodule F (mt7 F):=
   Submodule.span F
    ((((Finset.range (q₀+1)) ×ˢ (Finset.range (u+1))).filter
     (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧0≤v+(ji.1+ji.2:ℕ))).image fun ji=>
     muZ F^(q-ji.1)*MvPolynomial.X 0^ji.2)
  have hIm_eq:Im (q,v)=Submodule.map (muA F q v) (Submodule.map (muB F M) V_big):=by
   rw[Submodule.map_span,Submodule.map_span]
   apply le_antisymm
   · rw[Submodule.span_le]
     rintro _ hx
     rw[Finset.mem_coe,Finset.mem_image] at hx
     obtain⟨⟨j,i⟩,hji,rfl⟩:=hx
     simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
     rw[muS F (by omega) hji.2.1 (Int.toNat_of_nonneg hji.2.2.2.1)]
     exact Submodule.subset_span ⟨_,⟨_,Finset.mem_image.mpr ⟨(j,i),by
      simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      exact⟨hji.1,hji.2.1,hji.2.2.1,hji.2.2.2.1⟩,rfl⟩,rfl⟩,rfl⟩
   · rw[Submodule.span_le]
     rintro _ ⟨_,⟨_,hx,rfl⟩,rfl⟩
     rw[Finset.mem_coe,Finset.mem_image] at hx
     obtain⟨⟨j,i⟩,hji,rfl⟩:=hx
     simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
     by_cases haS:v+(j+i:ℕ)<S
     · rw[←muS F (by omega) hji.2.1 (Int.toNat_of_nonneg hji.2.2.2)]
       exact Submodule.subset_span (Finset.mem_image.mpr ⟨(j,i),by
        simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range]
        exact⟨hji.1,hji.2.1,hji.2.2.1,hji.2.2.2,haS⟩,rfl⟩)
     ·
      have hz:muB F M (muZ F^(q-j)*MvPolynomial.X 0^i)=0:=by
       have hlead:=muK F (muM F (muv F) (q-j))
        (muM F (mup F) i)
       have hm:(q-j)•mux 0 0+i•mux 1 0=mux i 0:=by
        ext s;fin_cases s<;>simp
       rw[hm] at hlead
       exact muC F hlead (by rw[muG];omega)
      rw[hz,map_zero];exact Submodule.zero_mem _
  rw[hIm_eq]
  have hV_supp (f:mt7 F) (hf:f∈V_big) (m:Fin 2 →₀ ℕ) (hm:m∈f.support):
    m 0+m 1≤q∧0≤(q:ℤ)+v+muF m:=by
   refine Submodule.span_induction (p:=fun P' _=>m∈P'.support →
    m 0+m 1≤q∧0≤(q:ℤ)+v+muF m) ?_ ?_ ?_ ?_ hf hm
   · rintro _ hx hm'
     rw[Finset.mem_coe,Finset.mem_image] at hx
     obtain⟨⟨j,i⟩,hji,rfl⟩:=hx
     simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
     have hlead:=muK F (muM F (muv F) (q-j))
      (muM F (mup F) i)
     have hme:(q-j)•mux 0 0+i•mux 1 0=mux i 0:=by
      ext s;fin_cases s<;>simp
     rw[hme] at hlead
     have hw_ge:i≤ muF m:=by
      by_cases h1:m=mux i 0
      · subst h1;simp[muG]
      · have hlt:=hlead.2.2 m hm' h1
        rw[muo] at hlt
        rcases hlt with h | ⟨h,_⟩<;>simp[muG] at h<;>omega
     have hdeg_le:m 0+m 1≤q:=by
      rw[MvPolynomial.mem_support_iff,MvPolynomial.X_pow_eq_monomial,
       MvPolynomial.coeff_mul_monomial'] at hm'
      split_ifs at hm' with hle
      · have hle_y:∀n (x:Fin 2 →₀ ℕ),x∈(muZ F^n).support→x 0+x 1≤n:=by
         intro n;induction n with
         | zero=>
          intro x hx;rw[pow_zero,MvPolynomial.support_one,Finset.mem_singleton] at hx
          subst hx;simp
         | succ n ihn=>
          intro x hx;rw[pow_succ,MvPolynomial.mem_support_iff,MvPolynomial.coeff_mul] at hx
          obtain⟨⟨a',b'⟩,hab',hnz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hx
          rw[Finset.mem_antidiagonal] at hab'
          have ha':=ihn a' (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz))
          have hb':b' 0+b' 1≤1:=by
           have hvnz:=right_ne_zero_of_mul hnz;unfold muZ at hvnz
           rw[MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_one,
            MvPolynomial.coeff_X,MvPolynomial.coeff_X] at hvnz
           by_cases h0:(0:Fin 2 →₀ ℕ)=b'
           · subst h0;simp
           · by_cases h1:Finsupp.single (0:Fin 2) 1=b'
             · subst h1;simp
             · by_cases h2:Finsupp.single (1:Fin 2) 1=b'
               · subst h2;simp
               · simp[h0,h1,h2] at hvnz
          rw[←hab'];simp;omega
        have hx:=hle_y (q-j) (m-Finsupp.single 0 i)
         (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm'))
        have h0:i≤ m 0:=by simpa using hle 0
        simp only[Finsupp.coe_tsub,Pi.sub_apply,Finsupp.single_eq_same,
         Finsupp.single_eq_of_ne (by decide:(1:Fin 2)≠0),Nat.sub_zero] at hx
        omega
      · exact(hm' rfl).elim
     exact⟨hdeg_le,by omega⟩
   · intro h;simp at h
   · intro P₁ P₂ _ _ hX hY hXY
     by_cases h1:m∈P₁.support
     · exact hX h1
     · exact hY (by
        rw[MvPolynomial.mem_support_iff] at h1 hXY ⊢
        push Not at h1;rw[MvPolynomial.coeff_add,h1,zero_add] at hXY;exact hXY)
   · intro c P₁ _ hX hcX
     exact hX (by
      rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_smul,smul_eq_mul] at hcX
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hcX))
  let W_big:=Submodule.map (muB F M) V_big
  have hinj_block:Function.Injective ((muA F q v).domRestrict W_big):=by
   intro x y hxy
   apply Subtype.ext
   obtain⟨f,hf,hx⟩:=x.2
   obtain⟨g,hg,hy⟩:=y.2
   change muA F q v x.1=muA F q v y.1 at hxy
   rw[←hx, ←hy] at hxy ⊢
   apply MvPolynomial.ext;intro m
   by_cases hm:m∈(muB F M f).support ∪ (muB F M g).support
   · have hcond:m 0+m 1≤q∧0≤(q:ℤ)+v+muF m:=by
      rcases Finset.mem_union.mp hm with h1 | h2
      · rw[MvPolynomial.mem_support_iff,mug] at h1
        split_ifs at h1 with hw
        · exact hV_supp f hf m (MvPolynomial.mem_support_iff.mpr h1)
        · exact(h1 rfl).elim
      · rw[MvPolynomial.mem_support_iff,mug] at h2
        split_ifs at h2 with hw
        · exact hV_supp g hg m (MvPolynomial.mem_support_iff.mpr h2)
        · exact(h2 rfl).elim
     have heval:=congrArg (fun H:ftk F=>
      (H.coeff (ftW (m 1) (q-m 0-m 1) (m 0))).coeff ((q:ℤ)+v+muF m).toNat) hxy
     change ((muA F q v (muB F M f)).coeff _).coeff _ =
      ((muA F q v (muB F M g)).coeff _).coeff _ at heval
     rw[mue,mue] at heval
     have hc:ftW (m 1) (q-m 0-m 1) (m 0) 0+ftW (m 1) (q-m 0-m 1) (m 0) 1 +
       ftW (m 1) (q-m 0-m 1) (m 0) 2=q ∧
       (((q:ℤ)+v+muF m).toNat:ℤ) =
       (q:ℤ)+v+(ftW (m 1) (q-m 0-m 1) (m 0) 2 +
        2*ftW (m 1) (q-m 0-m 1) (m 0) 0):=by
      simp only[ftZ,ftX,ftY]
      refine⟨by omega, ?_⟩
      have:muF m=m 0+2*m 1:=rfl
      omega
     rw[if_pos hc,if_pos hc] at heval
     have hme:mux (ftW (m 1) (q-m 0-m 1) (m 0) 2)
       (ftW (m 1) (q-m 0-m 1) (m 0) 0)=m:=by
      ext s;fin_cases s<;>simp
     rwa[hme] at heval
   · simp only[Finset.mem_union,MvPolynomial.mem_support_iff,not_or,not_not] at hm
     exact hm.1.trans hm.2.symm
  have hrangeB:LinearMap.range ((muA F q v).domRestrict W_big) =
    Submodule.map (muA F q v) W_big:=by
   ext y;simp[W_big]
  change Module.finrank F (Submodule.map (muA F q v) W_big)=_
  rw[←hrangeB, ←(LinearEquiv.ofInjective ((muA F q v).domRestrict W_big) hinj_block).finrank_eq]
  have hV_rel:
    Submodule.map (LinearMap.mulLeft F (muZ F^(w-q₀))) V_big =
    Submodule.map (LinearMap.mulLeft F (muZ F^(q-q₀+(q₀-w)))) (muO F q₀ w u (-v)):=by
   unfold muO
   rw[Submodule.map_span,Submodule.map_span]
   congr 1;ext f
   simp only[Set.mem_image,Finset.mem_coe,Finset.mem_image,exists_exists_and_eq_and]
   constructor
   · rintro ⟨⟨j,i⟩,hji,rfl⟩
     simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
     refine⟨(w-(j+i),i), ?_, ?_⟩
     · simp only[muN,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
       refine⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩
     · change muZ F^(q-q₀+(q₀-w))*(muZ F^(w-(j+i))*muY F^i) =
        muZ F^(w-q₀)*(muZ F^(q-j)*MvPolynomial.X 0^i)
       rw[muY,mul_pow]
       simp only[←mul_assoc, ←pow_add]
       congr 2;omega
   · rintro ⟨⟨c,i⟩,hci,rfl⟩
     simp only[muN,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hci
     refine⟨(w-c-i,i), ?_, ?_⟩
     · simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range]
       refine⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩
     · change muZ F^(w-q₀)*(muZ F^(q-(w-c-i))*MvPolynomial.X 0^i) =
        muZ F^(q-q₀+(q₀-w))*(muZ F^c*muY F^i)
       rw[muY,mul_pow]
       simp only[←mul_assoc, ←pow_add]
       congr 2;omega
  have hfin1:=muI F M (w-q₀) V_big
  have hfin2:=muI F M (q-q₀+(q₀-w)) (muO F q₀ w u (-v))
  rw[←hfin1,hV_rel,hfin2]
  exact muH F q₀ w u (-v) M
 haveI hfinite_Im (p:finIdx):Module.Finite F (Im p.1):=
  Module.Finite.span_of_finite F (Finset.finite_toSet _)
 rw[hrange_eq]
 have hsup_eq:(⨆ p∈finIdx,Im p)= ⨆ p:finIdx,Im p.1:=by
  rw[iSup_subtype']
 rw[hsup_eq]
 let sumMap:(∀p:finIdx,Im p.1) →ₗ[F] ftk F:=
  { toFun:=fun f=> ∑p:finIdx,(f p:ftk F)
    map_add':=fun f g=>by simp[Finset.sum_add_distrib]
    map_smul':=fun c f=>by simp[Finset.smul_sum] }
 have hsum_inj:Function.Injective sumMap:=by
  rw[injective_iff_map_eq_zero]
  intro f hf
  funext p
  apply Subtype.ext
  have hmem_p:(f p:ftk F)∈Im p.1:=(f p).2
  have hmem_rest:(f p:ftk F)∈ ⨆ (q:finIdx) (_:q≠p),Im q.1:=by
   have hsum0:(f p:ftk F) + ∑q∈Finset.univ.erase p,(f q:ftk F)=0:=by
    simpa[sumMap,Finset.add_sum_erase] using hf
   have hneg:(f p:ftk F)= - ∑q∈Finset.univ.erase p,(f q:ftk F):=
    eq_neg_of_add_eq_zero_left hsum0
   rw[hneg]
   refine Submodule.neg_mem _ (Submodule.sum_mem _ fun q hq=> ?_)
   have hne:q≠p:=(Finset.mem_erase.mp hq).1
   exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hne (f q).2)
  exact Submodule.disjoint_def.mp (iSupIndep_def.mp k5r p) _ hmem_p hmem_rest
 have hsum_range:LinearMap.range sumMap= ⨆ p:finIdx,Im p.1:=by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact Submodule.sum_mem _ fun p _=>Submodule.mem_iSup_of_mem p (f p).2
  · refine iSup_le fun p x hx=> ?_
    refine⟨fun q=>if h:q=p then ⟨x,h.symm ▸ hx⟩ else 0, ?_⟩
    dsimp only[sumMap,LinearMap.coe_mk,AddHom.coe_mk]
    rw[Finset.sum_eq_single p]
    · simp
    · intro q _ hqp;simp[hqp]
    · intro h';exact(h' (Finset.mem_univ _)).elim
 rw[←hsum_range, ←(LinearEquiv.ofInjective sumMap hsum_inj).finrank_eq,Module.finrank_pi_fintype]
 rw[Finset.sum_coe_sort finIdx (fun p=>Module.finrank F (Im p))]
 rw[Finset.sum_congr rfl (fun p hp=>hIm_finrank p hp)]
 unfold ftx fuL
 rw[Finset.sum_product]
 apply Finset.sum_congr rfl
 intro q hq
 rw[Finset.mem_range] at hq
 set q₀:=min q t
 have hswap:
   ∑v∈(Finset.range (w+S)).image (fun k:ℕ=>(k:ℤ)-w),
    ((muc q₀ w u (-v)).filter fun x=>x.1+x.2<((S:ℤ)-q-v).toNat).card =
   ∑a∈Finset.range (min q₀ w+1),
    let r:=min a (min (w-a) u)
    ∑i∈Finset.range (r+1),
     ((Finset.range (w+S)).filter fun k:ℕ=>
      let v:ℤ:=(k:ℤ)-w
      (-v)≤(w:ℤ)-a+(r-i)-((w-q₀)-(r-i):ℕ) ∧
      a+i<((S:ℤ)-q-v).toNat).card:=by
  rw[Finset.sum_image (fun k₁ _ k₂ _ h=>by omega)]
  have hinner (k:ℕ):
    ((muc q₀ w u (-((k:ℤ)-w))).filter
     fun x=>x.1+x.2<((S:ℤ)-q-((k:ℤ)-w)).toNat).card =
    ∑a∈Finset.range (min q₀ w+1),
     let r:=min a (min (w-a) u)
     ∑i∈Finset.range (r+1),
      if -((k:ℤ)-w)≤(w:ℤ)-a+(r-i)-((w-q₀)-(r-i):ℕ) ∧
        a+i<((S:ℤ)-q-((k:ℤ)-w)).toNat then 1 else 0:=by
   unfold muc
   rw[Finset.filter_filter,Finset.card_filter,Finset.sum_product]
   apply Finset.sum_congr rfl;intro a ha
   rw[Finset.mem_range] at ha
   set r:=min a (min (w-a) u)
   have hsub:Finset.range (r+1)⊆Finset.range (u+1):=Finset.range_mono (by omega)
   rw[←Finset.sum_subset hsub]
   · apply Finset.sum_congr rfl;intro i hi
     rw[Finset.mem_range] at hi
     have hir:i≤r:=by omega
     simp only[hir,true_and,Nat.cast_sub hir,r]
   · intro i _ hnot
     rw[Finset.mem_range] at hnot
     have hir:¬ i≤r:=by omega
     simp only[hir,false_and, ↓reduceIte,r]
  simp_rw [hinner]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro a _
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  rw[Finset.card_filter]
 rw[hswap]
 apply Finset.sum_congr rfl;intro a ha
 rw[Finset.mem_range] at ha
 set r:=min a (min (w-a) u)
 apply Finset.sum_congr rfl;intro i hi
 rw[Finset.mem_range] at hi
 set lo:ℕ:=a-(r-i)+((w-q₀)-(r-i))
 set hi_bnd:ℕ:=(S+w-(q+a+i))
 have hfilt:(Finset.range (w+S)).filter (fun k:ℕ=>
   let v:ℤ:=(k:ℤ)-w
   (-v)≤(w:ℤ)-a+(r-i)-((w-q₀)-(r-i):ℕ) ∧
   a+i<((S:ℤ)-q-v).toNat)=Finset.Ico lo hi_bnd:=by
  ext k
  simp only[Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
  constructor
  · rintro ⟨hk,h1,h2⟩;refine⟨by omega,by omega⟩
  · rintro ⟨h1,h2⟩;refine⟨by omega,by omega,by omega⟩
 rw[hfilt,Nat.card_Ico]
 omega
def ftK(D w t u A₀ A₁:ℕ):Submodule L dZ1 where
 carrier:={P | ∀e a s, ¬ (ftm D w t u e∧ftI A₀ A₁ s)→ftM P e a s=0}
 zero_mem':=by intro _ _ _ _;simp[ftM]
 add_mem':=by
  intro P Q hP hQ e a s hne
  rw[dZX.dZY.ftN,hP e a s hne,hQ e a s hne,add_zero]
 smul_mem':=by
  intro c P hP e a s hne
  rw[dZX.dZY.ftO,hP e a s hne,mul_zero]
private lemma ftS(s:Fin 2 →₀ ℕ)(H:dZ1)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((∑d∈H.support,MvPolynomial.monomial d
   (∑b∈(H.coeff d).support,Polynomial.monomial b (((H.coeff d).coeff b).coeff s))).coeff e).coeff a =
   ftM H e a s:=by
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 simp_rw [MvPolynomial.coeff_monomial]
 by_cases he:e∈H.support
 · rw[Finset.sum_eq_single e]
   · rw[if_pos rfl,Polynomial.finsetSum_coeff]
     simp_rw [Polynomial.coeff_monomial]
     by_cases ha:a∈(H.coeff e).support
     · rw[Finset.sum_eq_single a]
       · simp[ftM]
       · intro b _ hba;simp[hba]
       · intro h';exact absurd ha h'
     · rw[Finset.sum_eq_zero]
       · simp[ftM,Polynomial.notMem_support_iff.mp ha]
       · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb);simp[hba]
   · intro d _ hde;simp[hde]
   · intro h';exact absurd he h'
 · rw[Finset.sum_eq_zero]
   · simp[ftM,MvPolynomial.notMem_support_iff.mp he]
   · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd);simp[hde]
private def fua(s:Fin 2 →₀ ℕ):dZ1 →ₗ[L] ftk L where
 toFun P:= ∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support,Polynomial.monomial a (((P.coeff e).coeff a).coeff s))
 map_add' P Q:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,ftS,
   ftS,ftS,dZX.dZY.ftN]
 map_smul' c P:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  change ((∑d∈(c•P).support,MvPolynomial.monomial d
    (∑b∈((c•P).coeff d).support,Polynomial.monomial b ((((c•P).coeff d).coeff b).coeff s))).coeff e).coeff a =
   ((c • ∑d∈P.support,MvPolynomial.monomial d
    (∑b∈(P.coeff d).support,Polynomial.monomial b (((P.coeff d).coeff b).coeff s))).coeff e).coeff a
  rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,ftS,
   ftS,dZX.dZY.ftO,smul_eq_mul]
private lemma ftR(s:Fin 2 →₀ ℕ)(P:dZ1)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((fua s P).coeff e).coeff a=ftM P e a s:=
 ftS s P e a
def ft1{F:Type*} [Field F](x r:F):ftk F →ₐ[F] ftk F:=
 let base:Polynomial F →ₐ[F] Polynomial F:=
  Polynomial.aeval (Polynomial.X+Polynomial.C x)
 let ev:ftk F →ₐ[Polynomial F] ftk F:=
  MvPolynomial.aeval ![MvPolynomial.X 0+MvPolynomial.C (Polynomial.C r),MvPolynomial.X 1,MvPolynomial.X 2]
 (ev.restrictScalars F).comp (MvPolynomial.mapAlgHom (R:=F) base)
private def ft8{F:Type*} [Field F]:ftk F →ₐ[Polynomial F] ftk F:=
 MvPolynomial.aeval ![MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2]
private lemma ftQ {F : Type*} [Field F] (P : ftk F) (e : Fin 3 →₀ ℕ) (a : ℕ) :
    ((ft8 P).coeff e).coeff a =
      if 3 * e 0 ≤ a then (P.coeff e).coeff (a - 3 * e 0) else 0 := by
  classical
  have hmon (d : Fin 3 →₀ ℕ) (p : Polynomial F) :
      ft8 (MvPolynomial.monomial d p) =
        MvPolynomial.monomial d (Polynomial.X ^ (3 * d 0) * p) := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three]
    simp only [ft8, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow, map_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, MvPolynomial.algebraMap_eq, mul_pow, ← pow_mul]
    calc MvPolynomial.C p *
            ((MvPolynomial.C Polynomial.X ^ (3 * d 0) * MvPolynomial.X 0 ^ d 0) *
              MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2)
        = MvPolynomial.C (Polynomial.X ^ (3 * d 0) * p) *
            (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2) := by
          rw [map_mul MvPolynomial.C, map_pow MvPolynomial.C]; ring
      _ = MvPolynomial.monomial d (Polynomial.X ^ (3 * d 0) * p) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one, mul_one]
          apply congrArg (fun m => MvPolynomial.monomial m _)
          ext j; fin_cases j <;> simp
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  simp_rw [hmon, MvPolynomial.coeff_monomial]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · rw [if_pos rfl, Polynomial.coeff_X_pow_mul']
    · intro d _ hde; simp [hde]
    · intro h'; exact absurd he h'
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero]
      split_ifs <;> rfl
    · intro d hd; have hde : d ≠ e := fun h => he (h ▸ hd); simp [hde]
private lemma ft9(s:Fin 2 →₀ ℕ)(x r:L)(P:dZ1):
  ft8 (fua s (ftL x r P)) =
   ft4 L (ft1 x r (fua s P)):=by
 let scaleR3L:ftk L →ₗ[L] ftk L:=(ft8.restrictScalars L).toLinearMap
 let shearL:ftk L →ₗ[L] ftk L:=((ft4 L).restrictScalars L).toLinearMap
 change scaleR3L (fua s (ftL x r P)) =
  shearL (ft1 x r (fua s P))
 let inc:ftk L →+* dZ1:=
  MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=L)))
 let atPhysLoc:ftk L →ₐ[L] ftk L:=
  let base:Polynomial L →ₐ[L] Polynomial L:=Polynomial.aeval (Polynomial.X+Polynomial.C x)
  let ev:ftk L →ₐ[Polynomial L] ftk L:=
   MvPolynomial.aeval
    ![MvPolynomial.C (Polynomial.C r)+MvPolynomial.X 0 +
      MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
      MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2,
     MvPolynomial.X 1,
     MvPolynomial.X 2]
  (ev.restrictScalars L).comp (MvPolynomial.mapAlgHom (R:=L) base)
 have hcomm_hom:(ftL x r).toRingHom.comp inc=inc.comp atPhysLoc.toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro p
    have hatC:∀q:Polynomial ftJ,ftL x r (MvPolynomial.C q) =
      MvPolynomial.C (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L ftJ (Polynomial ftJ))
       (Polynomial.X (R:=ftJ)+Polynomial.C (MvPolynomial.C x))
       (fun _=>Commute.all _ _) q):=fun q=>by
     simp only[ftL,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_C,AlgHom.coe_restrictScalars',MvPolynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one,MvPolynomial.smul_eq_C_mul,mul_one]
     rfl
    have hlocC:atPhysLoc (MvPolynomial.C p) =
      MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p):=by
     simp only[atPhysLoc,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_C,AlgHom.coe_restrictScalars',AlgHom.coe_toRingHom,MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
    simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
    rw[show inc (MvPolynomial.C p)=MvPolynomial.C (p.map (MvPolynomial.C (R:=L))) from by
     simp only[inc,MvPolynomial.map_C,Polynomial.coe_mapRingHom]]
    rw[hatC,hlocC]
    dsimp only[inc]
    rw[MvPolynomial.map_C,Polynomial.coe_mapRingHom]
    apply congrArg MvPolynomial.C
    clear hlocC hatC
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂=>
     simp only[Polynomial.map_add,map_add]
     rw[h₁,h₂]
    | monomial k c=>
     rw[Polynomial.map_monomial,Polynomial.eval₂AlgHom_apply,
      Polynomial.eval₂_monomial,Polynomial.aeval_monomial,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
     simp only[IsScalarTower.toAlgHom_apply,Polynomial.algebraMap_eq,Algebra.smul_def,
      map_mul,Polynomial.map_C]
     rfl
  · intro j
    fin_cases j
    · have hL:ftL x r (MvPolynomial.X 0) =
        MvPolynomial.C (Polynomial.C (MvPolynomial.C r))+MvPolynomial.X 0 +
         MvPolynomial.C (Polynomial.X (R:=ftJ))*MvPolynomial.X 1 -
         MvPolynomial.C ((Polynomial.X (R:=ftJ))^2)*MvPolynomial.X 2:=by
       simp[ftL]
      have hR:atPhysLoc (MvPolynomial.X 0) =
        MvPolynomial.C (Polynomial.C r)+MvPolynomial.X 0 +
         MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
         MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:=by
       simp[atPhysLoc]
      simp only[Fin.zero_eta,Fin.isValue,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
       AlgHom.coe_toRingHom]
      rw[show inc (MvPolynomial.X 0)=MvPolynomial.X 0 from by simp only[inc,MvPolynomial.map_X],
       hL,hR]
      simp only[inc,map_sub,map_add,map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X,
       Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_X]
    · have hL:ftL x r (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[ftL]
      have hR:atPhysLoc (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[atPhysLoc]
      simp only[Fin.mk_one,Fin.isValue,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
       AlgHom.coe_toRingHom]
      rw[show inc (MvPolynomial.X 1)=MvPolynomial.X 1 from by simp only[inc,MvPolynomial.map_X],
       hL,hR];simp only[inc,MvPolynomial.map_X]
    · have hL:ftL x r (MvPolynomial.X 2)=MvPolynomial.X 2:=by simp[ftL]
      have hR:atPhysLoc (MvPolynomial.X 2)=MvPolynomial.X 2:=by simp[atPhysLoc]
      change ftL x r (inc (MvPolynomial.X 2))=inc (atPhysLoc (MvPolynomial.X 2))
      rw[show inc (MvPolynomial.X 2)=MvPolynomial.X 2 from by simp only[inc,MvPolynomial.map_X],
       hL,hR];simp only[inc,MvPolynomial.map_X]
 have heq_loc:ft8.toRingHom.comp atPhysLoc.toRingHom =
   (ft4 L).toRingHom.comp (ft1 x r).toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro p
    simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
     ft8,atPhysLoc,ft4,ft1,AlgHom.coe_comp,Function.comp_apply,
     MvPolynomial.mapAlgHom_apply,MvPolynomial.map_C,AlgHom.coe_restrictScalars',
     MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
  · intro j
    fin_cases j
    · change ft8 (atPhysLoc (MvPolynomial.X 0))=ft4 L (ft1 x r (MvPolynomial.X 0))
      simp only[ft8,atPhysLoc,ft4,ft1,AlgHom.coe_comp,Function.comp_apply,
       MvPolynomial.mapAlgHom_apply,MvPolynomial.map_X,AlgHom.coe_restrictScalars',
       MvPolynomial.aeval_X,Matrix.cons_val_zero,map_sub,map_add,map_mul,map_pow,
       MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq,Matrix.cons_val_one,Matrix.head_cons,
       Matrix.cons_val_two,Matrix.tail_cons]
      ring
    · change ft8 (atPhysLoc (MvPolynomial.X 1))=ft4 L (ft1 x r (MvPolynomial.X 1))
      simp only[ft8,atPhysLoc,ft4,ft1,AlgHom.coe_comp,Function.comp_apply,
       MvPolynomial.mapAlgHom_apply,MvPolynomial.map_X,AlgHom.coe_restrictScalars',
       MvPolynomial.aeval_X,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.head_cons]
    · change ft8 (atPhysLoc (MvPolynomial.X 2))=ft4 L (ft1 x r (MvPolynomial.X 2))
      simp only[ft8,atPhysLoc,ft4,ft1,AlgHom.coe_comp,Function.comp_apply,
       MvPolynomial.mapAlgHom_apply,MvPolynomial.map_X,AlgHom.coe_restrictScalars',
       MvPolynomial.aeval_X,Matrix.cons_val_two,Matrix.cons_val_one,Matrix.cons_val_zero,
       Matrix.head_cons,Matrix.tail_cons]
 have hcomm_slice (u:Fin 2 →₀ ℕ) (c:L) (Q:ftk L):
   fua s (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c))*inc Q) =
    if u=s then c•Q else 0:=by
  apply MvPolynomial.ext;intro d;apply Polynomial.ext;intro b
  rw[ftR,ftM,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  dsimp only[inc]
  rw[MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map,
   mul_comm,MvPolynomial.C_mul',MvPolynomial.coeff_smul,smul_eq_mul,
   MvPolynomial.coeff_monomial]
  split_ifs with hus
  · simp[MvPolynomial.coeff_smul,Polynomial.coeff_smul,mul_comm]
  · simp[hus]
 induction P using MvPolynomial.induction_on' with
 | add P₁ P₂ h₁ h₂=>simp only[map_add,h₁,h₂]
 | monomial e f=>
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂=>simp only[map_add (MvPolynomial.monomial e),map_add,h₁,h₂]
  | monomial a p=>
   induction p using MvPolynomial.induction_on' with
   | add p₁ p₂ h₁ h₂=>
    simp only[map_add (Polynomial.monomial a),map_add (MvPolynomial.monomial e),map_add,h₁,h₂]
   | monomial u c=>
    let Q0:ftk L:=MvPolynomial.monomial e (Polynomial.monomial a (1:L))
    have hsrc:MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial u c)) =
      MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c))*inc Q0:=by
     apply MvPolynomial.ext;intro d;apply Polynomial.ext;intro b
     rw[MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul]
     dsimp only[inc]
     rw[MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map,
      MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
     split_ifs with hde
     · rw[Polynomial.coeff_monomial,Polynomial.coeff_monomial,Finsupp.single_apply,
        Finsupp.single_apply]
       split_ifs with hba<;>simp
     · simp
    have hfix:ftL x r (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c))) =
      MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c)):=by
     simp only[ftL,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_C,AlgHom.coe_restrictScalars',AlgHom.coe_toRingHom,MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq,Polynomial.eval₂AlgHom_apply,Polynomial.eval₂_C]
     rfl
    have hcommQ:ftL x r (inc Q0)=inc (atPhysLoc Q0):=
     RingHom.congr_fun hcomm_hom Q0
    rw[hsrc,map_mul,hfix,hcommQ,hcomm_slice,hcomm_slice]
    split_ifs with hus
    · simp only[map_smul]
      exact congrArg (c • ·) (RingHom.congr_fun heq_loc Q0)
    · simp only[map_zero]
private lemma ft2{F:Type*} [Field F]{D w t u:ℕ}(x r:F)
  {P:ftk F}(hP:∀e a, ¬ ftm D w t u e→(P.coeff e).coeff a=0):
  ∀e a, ¬ ftm D w t u e→((ft1 x r P).coeff e).coeff a=0:=by
 classical
 have hmon (d:Fin 3 →₀ ℕ) (p:Polynomial F) (hd:ftm D w t u d):
   ∀e a, ¬ ftm D w t u e →
    ((ft1 x r (MvPolynomial.monomial d p)).coeff e).coeff a=0:=by
  intro e a hne
  have hexp:ft1 x r (MvPolynomial.monomial d p) =
    MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p) *
     (MvPolynomial.X 0+MvPolynomial.C (Polynomial.C r))^d 0 *
     MvPolynomial.X 1^d 1*MvPolynomial.X 2^d 2:=by
   rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),
    Fin.prod_univ_three]
   simp only[ft1,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
    MvPolynomial.map_C,MvPolynomial.map_X,
    AlgHom.coe_restrictScalars',AlgHom.coe_toRingHom,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons,MvPolynomial.algebraMap_eq,map_mul,map_pow]
   ring
  rw[hexp,add_pow,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,MvPolynomial.coeff_sum,
   Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero;intro k hk
  rw[Finset.mem_range] at hk
  have hm:MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p) *
    (MvPolynomial.X 0^k*MvPolynomial.C (Polynomial.C r)^(d 0-k)*((d 0).choose k:ftk F)) *
    MvPolynomial.X 1^d 1*MvPolynomial.X 2^d 2 =
    MvPolynomial.monomial (ftW k (d 1) (d 2))
     (Polynomial.aeval (Polynomial.X+Polynomial.C x) p *
      Polynomial.C r^(d 0-k)*((d 0).choose k:Polynomial F)):=by
   have hrearr:MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p) *
     (MvPolynomial.X 0^k*MvPolynomial.C (Polynomial.C r)^(d 0-k)*((d 0).choose k:ftk F)) *
     MvPolynomial.X 1^d 1*MvPolynomial.X 2^d 2 =
     MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p *
      Polynomial.C r^(d 0-k)*((d 0).choose k:Polynomial F)) *
     (MvPolynomial.X 0^k*MvPolynomial.X 1^d 1*MvPolynomial.X 2^d 2):=by
    simp only[map_mul,map_pow,map_natCast];ring
   rw[hrearr,MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial,MvPolynomial.C_mul_monomial,mul_one,mul_one,mul_one]
   apply congrArg (fun m=>MvPolynomial.monomial m _)
   ext s;fin_cases s<;>simp
  rw[hm,MvPolynomial.coeff_monomial]
  split_ifs with hje
  · exfalso;subst hje;apply hne
    unfold ftm at hd ⊢;simp only[ftZ,ftX,ftY]
    omega
  · simp
 intro e a hne
 rw[P.as_sum,map_sum,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 apply Finset.sum_eq_zero;intro d hd
 have hdtri:ftm D w t u d:=by
  by_contra hnot
  have hp0:P.coeff d=0:=Polynomial.ext fun b=>hP d b hnot
  exact MvPolynomial.mem_support_iff.mp hd hp0
 exact hmon d (P.coeff d) hdtri e a hne
private lemma ft5{F:Type*} [Field F](S:ℕ)(P:ftk F):
  ft6 F S (ft4 F P)=ft6 F S (ft4 F (ft6 F S P)):=by
 have hhi:∀Q:ftk F,(∀e a,a<S→(Q.coeff e).coeff a=0) →
   ft6 F S (ft4 F Q)=0:=by
  intro Q hQ
  have hmon (d:Fin 3 →₀ ℕ) (a:ℕ) (ha:S≤a):
    ft6 F S (ft4 F (MvPolynomial.monomial d (Polynomial.monomial a (1:F))))=0:=by
   have hfactor:MvPolynomial.monomial d (Polynomial.monomial a (1:F)) =
     MvPolynomial.C (Polynomial.monomial a (1:F))*MvPolynomial.monomial d 1:=by
    rw[MvPolynomial.C_mul_monomial,mul_one]
   have hC:ft4 F (MvPolynomial.C (Polynomial.monomial a (1:F))) =
     MvPolynomial.C (Polynomial.monomial a (1:F)):=by
    simp[ft4]
   rw[hfactor,map_mul,hC]
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro b
   rw[ftP]
   split_ifs with hb
   · rw[MvPolynomial.coeff_C_mul,Polynomial.monomial_one_right_eq_X_pow,
      Polynomial.coeff_X_pow_mul',if_neg (by omega)]
     simp
   · simp
  let shearF:ftk F →ₗ[F] ftk F:=((ft4 F).restrictScalars F).toLinearMap
  change ft6 F S (shearF Q)=0
  have hQsum:Q= ∑d∈Q.support, ∑a∈(Q.coeff d).support,
    ((Q.coeff d).coeff a)•MvPolynomial.monomial d (Polynomial.monomial a (1:F)):=by
   apply MvPolynomial.ext;intro d
   rw[MvPolynomial.coeff_sum]
   by_cases hd:d∈Q.support
   · rw[Finset.sum_eq_single d]
     · apply Polynomial.ext;intro a
       rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(Q.coeff d).support
       · rw[Finset.sum_eq_single a]
         · simp[MvPolynomial.coeff_monomial]
         · intro b _ hba
           simp[MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,hba]
         · intro h';exact absurd ha h'
       · rw[Finset.sum_eq_zero]
         · exact Polynomial.notMem_support_iff.mp ha
         · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb)
           simp[MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,hba]
     · intro d' _ hd'
       rw[MvPolynomial.coeff_sum]
       exact Finset.sum_eq_zero fun b _=>by simp[MvPolynomial.coeff_monomial,hd']
     · intro h';exact absurd hd h'
   · rw[Finset.sum_eq_zero]
     · exact MvPolynomial.notMem_support_iff.mp hd
     · intro d' hd';have hde:d'≠d:=fun h=>hd (h ▸ hd')
       rw[MvPolynomial.coeff_sum]
       exact Finset.sum_eq_zero fun b _=>by simp[MvPolynomial.coeff_monomial,hde]
  rw[hQsum,map_sum,map_sum]
  apply Finset.sum_eq_zero;intro d _
  rw[map_sum,map_sum]
  apply Finset.sum_eq_zero;intro a ha
  have hge:S≤a:=by
   by_contra hlt;push Not at hlt
   exact Polynomial.mem_support_iff.mp ha (hQ d a hlt)
  rw[map_smul,map_smul,show ft6 F S (shearF (MvPolynomial.monomial d (Polynomial.monomial a 1)))=0 from hmon d a hge,smul_zero]
 have hdiff:=hhi (P-ft6 F S P) (fun e a ha=>by
  rw[MvPolynomial.coeff_sub,Polynomial.coeff_sub,ftP,if_pos ha,sub_self])
 rw[map_sub,map_sub,sub_eq_zero] at hdiff
 exact hdiff
set_option maxSynthPendingDepth 16 in
theorem khc{D w t u A₀ A₁ S:ℕ}{U:Submodule L dZ1}
  [Module.Finite L U](hU:U≤ftK D w t u A₀ A₁)(word:I→ L):
  Module.finrank L U ≤
   Fintype.card I*((A₀+1)*(A₁+1)*ftx S D w t u) +
    Module.finrank L (U⊓ft7 word S:Submodule L dZ1):=by
 classical
 let RectSet:Finset (Fin 2 →₀ ℕ):=
  ((Finset.range (A₀+1)) ×ˢ (Finset.range (A₁+1))).map
   ⟨fun p=>Finsupp.equivFunOnFinite.symm ![p.1,p.2],by
    intro p₁ p₂ h
    have h0:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) h
    have h1:=congrArg (fun f:Fin 2 →₀ ℕ=>f 1) h
    ext<;>simpa using (by first | exact h0 | exact h1)⟩
 have hRect_card:RectSet.card=(A₀+1)*(A₁+1):=by
  simp[RectSet]
 have hRect_mem (s:Fin 2 →₀ ℕ):s∈RectSet↔ftI A₀ A₁ s:=by
  simp only[RectSet,Finset.mem_map,Finset.mem_product,Finset.mem_range,
   Function.Embedding.coeFn_mk,ftI]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩;simp;omega
  · rintro ⟨h0,h1⟩;refine⟨(s 0,s 1),⟨by omega,by omega⟩, ?_⟩
    ext j;fin_cases j<;>simp
 let ImType:=LinearMap.range (ft3 L S D w t u)
 let φ_single (i:I) (s:RectSet):U →ₗ[L] ImType:=
  { toFun:=fun P=>
     let Qloc:ftk L:=ft6 L S (ft1 (d0b i) (word i) (fua s.1 P.1))
     have hQmem:Qloc∈ftl L S D w t u:=by
      intro e a hnot
      rw[ftP]
      split_ifs with ha
      · exact ft2 (d0b i) (word i)
         (fun e' a' hnt=>by
          rw[ftR]
          exact hU P.2 e' a' s.1 (fun hc=>hnt hc.1)) e a (fun ht=>hnot ⟨ht,ha⟩)
      · rfl
     ⟨ft3 L S D w t u ⟨Qloc,hQmem⟩,⟨⟨Qloc,hQmem⟩,rfl⟩⟩
    map_add':=fun P Q=>by
     apply Subtype.ext
     change ft6 L S (ft4 L (ft6 L S (ft1 (d0b i) (word i)
       (fua s.1 (P.1+Q.1))))) =
      ft6 L S (ft4 L (ft6 L S (ft1 (d0b i) (word i)
       (fua s.1 P.1)))) +
      ft6 L S (ft4 L (ft6 L S (ft1 (d0b i) (word i)
       (fua s.1 Q.1))))
     simp only[map_add]
    map_smul':=fun c P=>by
     apply Subtype.ext
     let shearL:ftk L →ₗ[L] ftk L:=((ft4 L).restrictScalars L).toLinearMap
     change ft6 L S (shearL (ft6 L S (ft1 (d0b i) (word i)
       (fua s.1 (c•P.1))))) =
      c•ft6 L S (shearL (ft6 L S (ft1 (d0b i) (word i)
       (fua s.1 P.1))))
     simp only[map_smul] }
 let Φ:U →ₗ[L] (I→RectSet→ImType):=
  LinearMap.pi fun i=>LinearMap.pi fun s=>φ_single i s
 have hker_le:Module.finrank L (LinearMap.ker Φ) ≤
   Module.finrank L (U⊓ft7 word S:Submodule L dZ1):=by
  let incl:LinearMap.ker Φ →ₗ[L] (U⊓ft7 word S:Submodule L dZ1):=
   { toFun:=fun x=>⟨x.1.1,x.1.2,by
      intro i e a s hlt
      by_cases hs:ftI A₀ A₁ s
      · have hzero:=congrFun (congrFun (LinearMap.mem_ker.mp x.2) i) ⟨s,(hRect_mem s).mpr hs⟩
        have hval:ft6 L S (ft4 L (ft1 (d0b i) (word i)
          (fua s x.1.1)))=0:=by
         have h1:=congrArg Subtype.val hzero
         change ft6 L S (ft4 L (ft6 L S (ft1 (d0b i) (word i)
          (fua s x.1.1))))=0 at h1
         rwa[←ft5] at h1
        rw[←ft9] at hval
        have hc:=congrArg (fun H:ftk L=>(H.coeff e).coeff (a+3*e 0)) hval
        rw[ftP,if_pos hlt,ftQ,if_pos (by omega),
         Nat.add_sub_cancel,ftR] at hc
        simpa using hc
      · have hslice0:fua s x.1.1=0:=by
         apply MvPolynomial.ext;intro d;apply Polynomial.ext;intro b
         rw[ftR]
         simpa using hU x.1.2 d b s (fun hc=>hs hc.2)
        have hsc:=ft9 s (d0b i) (word i) x.1.1
        rw[hslice0,map_zero,map_zero] at hsc
        have hc:=congrArg (fun H:ftk L=>(H.coeff e).coeff (a+3*e 0)) hsc
        rw[ftQ,if_pos (by omega),Nat.add_sub_cancel,ftR] at hc
        simpa using hc⟩
     map_add':=fun x y=>rfl
     map_smul':=fun c x=>rfl }
  have hinj:Function.Injective incl:=fun x y h=>by
   apply Subtype.ext;apply Subtype.ext
   exact congrArg (fun z:(U⊓ft7 word S:Submodule L dZ1)=>(z:dZ1)) h
  haveI:Module.Finite L (U⊓ft7 word S:Submodule L dZ1):=
   Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  exact LinearMap.finrank_le_finrank_of_injective hinj
 have hfin_im:Module.Finite L ImType:=by
  have hfin_loc:Module.Finite L (ftl L S D w t u):=by
   let idxSet:=((Finset.range (D+1)) ×ˢ ((Finset.range (D+1)) ×ˢ
    ((Finset.range (D+1)) ×ˢ (Finset.range S)))).image fun p=>
    MvPolynomial.monomial (ftW p.1 p.2.1 p.2.2.1) (Polynomial.monomial p.2.2.2 (1:L))
   have hle:ftl L S D w t u≤Submodule.span L (idxSet:Set (ftk L)):=by
    intro P hP
    have hPsum:P= ∑e∈P.support, ∑a∈(P.coeff e).support,
      ((P.coeff e).coeff a)•MvPolynomial.monomial e (Polynomial.monomial a (1:L)):=by
     apply MvPolynomial.ext;intro e
     rw[MvPolynomial.coeff_sum]
     by_cases he:e∈P.support
     · rw[Finset.sum_eq_single e]
       · apply Polynomial.ext;intro a
         rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
         by_cases ha:a∈(P.coeff e).support
         · rw[Finset.sum_eq_single a]
           · simp[MvPolynomial.coeff_monomial]
           · intro b _ hba
             simp[MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,hba]
           · intro h';exact absurd ha h'
         · rw[Finset.sum_eq_zero]
           · exact Polynomial.notMem_support_iff.mp ha
           · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb)
             simp[MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,hba]
       · intro d _ hde
         rw[MvPolynomial.coeff_sum]
         exact Finset.sum_eq_zero fun b _=>by simp[MvPolynomial.coeff_monomial,hde]
       · intro h';exact absurd he h'
     · rw[Finset.sum_eq_zero]
       · exact MvPolynomial.notMem_support_iff.mp he
       · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd)
         rw[MvPolynomial.coeff_sum]
         exact Finset.sum_eq_zero fun b _=>by simp[MvPolynomial.coeff_monomial,hde]
    rw[hPsum]
    refine Submodule.sum_mem _ fun e _=>Submodule.sum_mem _ fun a ha=>
     Submodule.smul_mem _ _ ?_
    have hc:ftm D w t u e∧a<S:=by
     by_contra hnot;exact Polynomial.mem_support_iff.mp ha (hP e a hnot)
    refine Submodule.subset_span (Finset.mem_image.mpr ⟨(e 0,e 1,e 2,a), ?_, ?_⟩)
    · simp only[Finset.mem_product,Finset.mem_range];unfold ftm at hc;omega
    · apply congrArg (fun d=>MvPolynomial.monomial d _);ext s;fin_cases s<;>simp
   haveI:Module.Finite L (Submodule.span L (idxSet:Set (ftk L))):=
    Module.Finite.span_of_finite L (Finset.finite_toSet _)
   exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact LinearMap.finiteDimensional_range (ft3 L S D w t u)
 have htarget:Module.finrank L (I→RectSet→ImType) =
   Fintype.card I*((A₀+1)*(A₁+1)*ftx S D w t u):=by
  rw[Module.finrank_pi_fintype]
  simp only[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
   smul_eq_mul,hRect_card]
  dsimp only[ImType]
  rw[ftw L S D w t u]
 have hnull:=Φ.finrank_range_add_finrank_ker
 have hrange_le:Module.finrank L (LinearMap.range Φ) ≤
   Fintype.card I*((A₀+1)*(A₁+1)*ftx S D w t u):=
  (LinearMap.range Φ).finrank_le.trans_eq htarget
 omega
end LocalOrdContact
end
end dRo.dRr
