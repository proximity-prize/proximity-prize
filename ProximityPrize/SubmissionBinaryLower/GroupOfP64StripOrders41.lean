import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7All
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.u9o
section
open Polynomial ufW cfU u3d uwY dhi u9n flO Module
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def dLQ(s:ℕ)(u:ℕ×ℕ×ℕ):=(s-1-u.1,u.2)
def strip(s B μ:ℕ)(L:ℕ->ℕ):=
 (box B (fun b=>min s (b+μ)) L).image (dLQ s)
lemma fQJ(s B μ:ℕ)(L:ℕ->ℕ)(a b l:ℕ):
  (a,b,l)∈strip s B μ L↔a< s/\b< B/\l< L b/\s<=a+b+μ:=by
 rw[strip,Finset.mem_image]
 constructor
 ·rintro⟨⟨a',b',l'⟩,hp,eq⟩
  simp only[dLQ,Prod.mk.injEq] at eq
  rw[cdL] at hp
  obtain⟨rfl,rfl,rfl⟩:=eq
  omega
 ·rintro⟨ha,hb,hl,hh⟩
  refine⟨(s-1-a,b,l),?_,?_⟩
  ·rw[cdL]
   omega
  ·simp only[dLQ,Prod.mk.injEq]
   exact⟨by omega,trivial⟩
lemma fNM(s B μ:ℕ)(L:ℕ->ℕ):
  (strip s B μ L).card= ∑ b∈Finset.range B,min s (b+μ)*L b:=by
 rw[strip,Finset.card_image_of_injOn,ar8]
 rintro⟨a,b,l⟩ ha ⟨a',b',l'⟩ hb he
 simp only[dLQ,Prod.mk.injEq] at he ⊢
 simp only[Finset.mem_coe,cdL] at ha hb
 omega
def aIp(s h q e:ℕ):=strip s (s+h) 0 (fun b=>e+q*s+1-q*b)
def mult(s μ q d e:ℕ):=strip s s μ (fun b=>e+q*s+1-(d+q*b))
lemma fTo(s h q e a b l:ℕ):
  (a,b,l)∈aIp s h q e↔(a,b,l)∈cRw s h q e/\s<=a+b:=by
 rw[aIp,fQJ,mem_broad]
 omega
lemma fTn(s μ q d e a b l:ℕ):
  (a,b,l)∈mult s μ q d e↔(a,b,l)∈csD s q d e/\s<=a+b+μ:=by
 rw[mult,fQJ,ftU]
 omega
lemma miA(S:Tri)(s μ h q d e:ℕ)(y:ctA μ S)
  (h0:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (A:S.natDegree<=h)(z:ah1 0 q 1 d S):
  finrank F (LinearMap.range (phi S s h q e))+(mult s μ q d e).card<=(aIp s h q e).card:=by
 let f:=aIp s h q e
 let c:=mult s μ q d e
 have o:c⊆csD s q d e:=by
  rintro⟨a,b,l⟩ hp
  exact((fTn s μ q d e a b l).mp hp).1
 have t: ∀ p∈c,p.1<s:=by
  rintro⟨a,b,l⟩ hp
  exact((ftU s q d e a b l).mp (o hp)).1
 have g: ∀ G∈supp (F:=F) c,∀ a b l,
   a<s->c3 (S*G) a b l≠0->(a,b,l)∈f:=by
  intro G w a b l u r
  refine(fTo s h q e a b l).mpr
   ⟨mgD S G s h q d e A z (iIp o w) a b l u r,?_⟩
  have C:ctA (s-μ) G:=by
   intro i j H
   ext k
   exact w i j k (by rw[show c=mult s μ q d e from rfl,fTn];omega)
  by_contra! h
  have zero:=l7Q y C a b (by omega)
  exact r (by simp[c3,zero])
 have m:=l3A S s f c h0 t g
 have n:LinearMap.range (cPI S f c)<=LinearMap.ker (quotientMap s S f):=by
  rintro _ ⟨G,rfl⟩
  rw[LinearMap.mem_ker]
  change Ideal.Quotient.mkₐ F _ _=0
  rw[Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (l3B S s f c g G)
 have E:c.card<=finrank F (LinearMap.ker (quotientMap s S f)):=by
  rw[<- frc (F:=F) c,<- LinearMap.finrank_range_of_inj m]
  exact Submodule.finrank_mono n
 have D:LinearMap.range (phi S s h q e)<=LinearMap.range (quotientMap s S f):=by
  rintro _ ⟨G,rfl⟩
  refine⟨⟨_,?_⟩,rfl⟩
  intro a b l r
  by_cases u:s<=a+b
  ·exact inO G.1 s h q e G.2 a b l
    (fun B=>r ((fTo s h q e a b l).mpr ⟨B,u⟩))
  ·have v: ¬ s<=b:=by omega
   simp[c3,Polynomial.coeff_X_pow_mul',v]
 have x:=LinearMap.finrank_range_add_finrank_ker (quotientMap s S f)
 rw[frc] at x
 exact(Nat.add_le_add (Submodule.finrank_mono D) E).trans x.le
lemma iBK(s h q e:ℕ):
  (aIp s h q e).card=
   (∑ b∈Finset.range s,b*(e+q*s+1-q*b))+(a5A s h q e).card:=by
 rw[aIp,fNM,Finset.sum_range_add,fNL]
 congr 1
 ·apply Finset.sum_congr rfl
  intro b a
  rw[add_zero,min_eq_right (Finset.mem_range.mp a).le]
 ·apply Finset.sum_congr rfl
  intro b _
  rw[add_zero,min_eq_left (by omega:s<=s+b),Nat.mul_add]
  congr 1
  omega
lemma mJ8(s μ h q d e:ℕ)(p:μ<=s):
  (aIp s h q e).card+(s-μ)*(μ*e) <=
   (mult s μ q d e).card+(a5A s h q e).card+s*(μ*d)+(s*s/2)*d:=by
 have a: ∀ b∈Finset.range s,
   b*(e+q*s+1-q*b)+(if b< s-μ then μ*e else 0) <=
   min s (b+μ)*(e+q*s+1-(d+q*b))+(μ*d+b*d):=by
  intro b k
  have le:=Nat.mul_le_mul_left q (Finset.mem_range.mp k).le
  have o:e+q*s+1-q*b<=(e+q*s+1-(d+q*b))+d:=by omega
  have n:e<=(e+q*s+1-(d+q*b))+d:=by omega
  have j:=Nat.mul_le_mul_left b o
  split_ifs with h
  ·rw[min_eq_right (by omega:b+μ<=s)]
   have f:=Nat.mul_le_mul_left μ n
   nlinarith only[j,f]
  ·have f:=Nat.mul_le_mul_right (e+q*s+1-(d+q*b)) (show b<=min s (b+μ) by
    have:=Finset.mem_range.mp k
    omega)
   nlinarith only[j,f,Nat.zero_le (μ*d)]
 have g:=Finset.sum_le_sum a
 have c:(Finset.range s).filter (fun b=>b< s-μ)=Finset.range (s-μ):=by
  ext b;simp only[Finset.mem_filter,Finset.mem_range];omega
 have l:(∑ b∈Finset.range s,b)<=s*s/2:=by
  rw[Finset.sum_range_id]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
 have m:=Nat.mul_le_mul_right d l
 rw[Finset.sum_add_distrib,<- Finset.sum_filter,c,Finset.sum_add_distrib,Finset.sum_add_distrib,
  <- Finset.sum_mul] at g
 simp only[Finset.sum_const,Finset.card_range,smul_eq_mul] at g
 rw[<- Finset.sum_mul] at g
 rw[iBK,mult,fNM,<- Nat.mul_assoc (s-μ)]
 omega
def upper(s h d μ e:ℕ):=
 s*(h-μ)*e+s*(h+μ*d)+μ*μ*e+(s*s/2)*d
lemma iAZ(S:Tri)(s μ h q d e:ℕ)(c:ctA μ S)
  (h0:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (g:S.natDegree<=h)(f:ah1 0 q 1 d S)(b:μ<=h)(a:μ<=s):
  finrank F (LinearMap.range (phi S s h q e))<=upper s h d μ e:=by
 have o:=miA S s μ h q d e c h0 g f
 have l:=mJ8 s μ h q d e a
 have n:=hEa.lXV s h q e
 have m:upper s h d μ e+(s-μ)*(μ*e)=
   s*h*(e+1)+s*(μ*d)+(s*s/2)*d:=by
  unfold upper
  have j:=congrArg (fun x=>s*x*e) (Nat.sub_add_cancel b)
  have k:=congrArg (fun x=>x*μ*e) (Nat.sub_add_cancel a)
  nlinarith only[j,k]
 omega
end
section
open Polynomial ufW Fa ukO ecy ecz
 upF uwY u9l hCK BCHKSSubstitutionVanish
 u9n u3d dhi Module ut7 umQ
variable {F ι:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
lemma fpX(R:Tri)(x:F)(y:F[X])(D W q e h d s μ ν:ℕ)
  (a:Polynomial (Polynomial F))(o:y.natDegree<=q)
  (b:ahY R x y μ)
  (k:(ad8 R x y).map (Polynomial.constantCoeff (R:=Polynomial F))=
   Polynomial.X^ν*a)
  (C:a.coeff 0≠0)(r:R.natDegree<=h)(p:ah1 0 q 1 d R)
  (g:μ<=h)(j:μ<=s)(_hνs:ν<=s)(_hqd:q*μ<=d)
  (n:upper s h d μ e<(aF8 D W q e h).card):
  ∃ H:Tri,H≠0/\Fe.Gl.tG H D<=W /\
   H.natDegree<h/\ah1 0 q 1 e H/\dy8 R H x y s:=by
 classical
 let S:=ad8 R x y
 let f:=(phi S s h q e).comp (restriction x y D W q e h s)
 have z:=iAZ S s μ h q d e b (by rw[k];exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (by intro h;simp[h] at C))
  ((egk R x y).trans r) (uw4 R x y q d p o)
  g j
 have E:finrank F (LinearMap.range f)<=upper s h d μ e:=
  (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans z
 have v:LinearMap.ker f ≠ ⊥ :=by
  intro m
  have u:=f.finrank_range_add_finrank_ker
  rw[m,finrank_bot,add_zero,frc] at u
  omega
 obtain⟨H,hH,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot v
 have c:H.1≠0:=fun m=>hn (Subtype.ext m)
 have l:=fng D W q e h c H.2
 refine⟨H.1,c,l.1,l.2.1,l.2.2,mky R H.1 x y s ?_⟩
 have w:(Polynomial.X:Tri)^s*jS (a5A s h q e) (ad8 H.1 x y) ∈
   brL s S:=by
  change Ideal.Quotient.mkₐ F _ _=0 at hH
  rw[Ideal.Quotient.mkₐ_eq_mk] at hH
  exact Ideal.Quotient.eq_zero_iff_mem.mp hH
 obtain⟨A,hA⟩:=elu s (a5A s h q e) (ad8 H.1 x y)
  (mmQ x y D W q e h s o H.1 H.2)
 have t:ad8 H.1 x y-jS (a5A s h q e) (ad8 H.1 x y) ∈
   brL s S:=by
  rw[hA]
  exact Ideal.mul_mem_right _ _ (hRe s S)
 have B:=add_mem (Ideal.mul_mem_left _ ((Polynomial.X:Tri)^s) t) w
 simpa only[mul_sub,sub_add_cancel] using B
lemma frq(R:Tri)(l:Irreducible R)
  (D w W q e d m s ν:ℕ)(u:wd R D<=w)(f:ah1 0 q 1 d R)
  (ω:ι ↪ F)(y:ι->F[X])(i:ι)(J:(y i).natDegree<=q)
  (g:Polynomial (Polynomial F))
  (t:(ad8 R (ω i) (y i)).map (Polynomial.constantCoeff (R:=Polynomial F))=
   Polynomial.X^ν*g)
  (I:g.coeff 0≠0)(n:Da R (ω i) (y i)<=R.natDegree)
  (o:Da R (ω i) (y i)<=s)(p:ν<=s)
  (v:q*Da R (ω i) (y i)<=d)
  (k:upper s R.natDegree d (Da R (ω i) (y i)) e <
   (aF8 D W q e R.natDegree).card)
  (S:Finset F)(P:F->F[X])(A:F->Finset ι)(r:F->ℕ)
  (B: ∀ z∈S,(P z).natDegree<=D)
  (a: ∀ z∈S,triEval R z (P z)=0)
  (b: ∀ z∈S,axs R (P z) z≠0)
  (G: ∀ z∈S,r z<=m+1)
  (x: ∀ z∈S,∀ j∈A z,1<=Da R (ω j) (y j))
  (c: ∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)
  (h: ∀ z∈S,(P z).eval (ω i)≠(y i).eval z)
  (C: ∀ z∈S,∀ ρ < r z,
   2*(ρ:ℤ)*((w:ℤ)-D - ∑ j∈A z,((Da R (ω j) (y j)-1:ℕ):ℤ)) <
    (s:ℤ)-W):
  ∑ z∈S,r z<=(R.natDegree-1)*d+R.natDegree*e:=by
 obtain⟨H,hH,hHw,hHdeg,hHyz,chb⟩:=u9o.fpX
  R (ω i) (y i) D W q e R.natDegree d s (Da R (ω i) (y i)) ν g J
  (djl R (ω i) (y i)) t I le_rfl f n o p v k
 have E:=hEf.fwg R H l hH hHdeg D w W d e m s u hHw
  (uwg R q d f) (uwg H q e hHyz)
  ω y (fun j=>Da R (ω j) (y j)) i chb S P A r B a b G x
  (fun _ _ j _=>djl R (ω j) (y j)) c h C
 exact E.trans (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _)
def aG3(h d μ E σ:ℕ):=2*σ*(h-μ)*E+d*σ*σ
def linear(h d μ E σ:ℕ):=2*(σ*(h+μ*d)+μ*μ*E)
lemma meS(T h d μ E σ:ℕ):
  2*upper (T*σ) h d μ (T*E)<=T^2*aG3 h d μ E σ+T*linear h d μ E σ:=by
 have a:=Nat.mul_le_mul_right d (Nat.mul_div_le ((T*σ)*(T*σ)) 2)
 unfold upper aG3 linear
 nlinarith only[a]
lemma fpY(D q d h μ ν U E σ T₀:ℕ)
  (m:0<U)(k:0<E)(j:0<σ)
  (a:aG3 h d μ E σ<2*h*U*E):
  ∃ T:ℕ,T₀<=T/\0<T/\μ<=T*σ/\ν<=T*σ /\
   upper (T*σ) h d μ (T*E) <
    (aF8 D (T*U) q (T*E) h).card:=by
 let A:=aG3 h d μ E σ
 let B:=linear h d μ E σ
 let L:=2*h*U*E
 let K:=2*h*h*(D*E+q*U)
 have e:(A:ℤ)<L:=by exact_mod_cast a
 obtain⟨T,hT,hTpos,hgap⟩:=urO.hJK A L (B+K) 0
  (T₀+h*D+q*h+μ+ν+1) e
 have g:h*D<=T*U:=by
  have o:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt m)
  omega
 have f:q*h<=T*E:=by
  have o:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt k)
  omega
 have l:T<=T*σ:=by simpa using Nat.mul_le_mul_left T (Nat.succ_le_of_lt j)
 have b:2*(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ)=
   (T:ℤ)^2*L-T*K+2*q*(h:ℤ)^3*D:=by
  rw[Nat.cast_sub g,Nat.cast_sub f]
  dsimp[L,K]
  push_cast
  ring
 have c:(upper (T*σ) h d μ (T*E):ℤ) <
   (h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ):=by
  have r:=meS T h d μ E σ
  have s:(2:ℤ)*upper (T*σ) h d μ (T*E)<=(T:ℤ)^2*A+T*B:=by exact_mod_cast r
  have p:(0:ℤ)<=q*(h:ℤ)^3*D:=by positivity
  push_cast at hgap
  nlinarith only[s,b,hgap,p]
 refine⟨T,by omega,hTpos,by omega,by omega, ?_⟩
 have n:(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ) <=
   (aF8 D (T*U) q (T*E) h).card:=by
  exact_mod_cast hE8 D (T*U) q (T*E) h
 exact_mod_cast c.trans_le n
lemma cpz(R:Tri)(t:Irreducible R)
  (D w q d U E σ C ν:ℕ)(r:wd R D<=w)(s:ah1 0 q 1 d R)
  (ω:ι ↪ F)(y:ι->F[X])(i:ι)(hy:(y i).natDegree<=q)
  (l:Polynomial (Polynomial F))
  (H:(ad8 R (ω i) (y i)).map (Polynomial.constantCoeff (R:=Polynomial F))=
   Polynomial.X^ν*l)
  (hu:l.coeff 0≠0)(v:Da R (ω i) (y i)<=R.natDegree)
  (K:q*Da R (ω i) (y i)<=d)
  (W:0<U)(Q:0<E)(G:0<C)(x:U<σ)
  (n:aG3 R.natDegree d (Da R (ω i) (y i)) E σ <
   2*R.natDegree*U*E)
  (S:Finset F)(P:F->F[X])(A:F->Finset ι)(a:F->ℕ)
  (N: ∀ z∈S,(P z).natDegree<=D)
  (g: ∀ z∈S,triEval R z (P z)=0)
  (b: ∀ z∈S,axs R (P z) z≠0)
  (L: ∀ z∈S,∀ j∈A z,1<=Da R (ω j) (y j))
  (c: ∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)
  (o: ∀ z∈S,(P z).eval (ω i)≠(y i).eval z)
  (h: ∀ z∈S,2*(a z:ℤ)*axu R ω y (A z) w D<=C*((σ:ℤ)-U)):
  ∑ z∈S,a z<=R.natDegree*C*E:=by
 classical
 let μ:=Da R (ω i) (y i)
 have e:aG3 R.natDegree d μ (C*E) (C*σ) <
   2*R.natDegree*(C*U)*(C*E):=by
  have J:aG3 R.natDegree d μ (C*E) (C*σ)=
    C^2*aG3 R.natDegree d μ E σ:=by
   unfold aG3
   ring
  rw[J]
  have O:=Nat.mul_lt_mul_of_pos_left n (show 0<C^2 by positivity)
  convert O using 1<;>ring
 let B:=(R.natDegree-1)*d
 obtain⟨T,hTB,hT,hμs,hνs,hdim⟩:=fpY D q d R.natDegree μ ν
  (C*U) (C*E) (C*σ) (B+1) (Nat.mul_pos G W) (Nat.mul_pos G Q)
  (Nat.mul_pos G (by omega)) e
 let m:=T * ∑ z∈S,a z
 have V: ∀ z∈S,0<=axu R ω y (A z) w D:=by
  intro z k
  exact hN2 R (P z) z D w r (N z k) (b z k) ω y (A z)
   (fun j=>Da R (ω j) (y j)) (fun j _=>djl R (ω j) (y j)) (c z k)
 have I:=u9o.frq R t D w (T*(C*U)) q (T*(C*E)) d m
  (T*(C*σ)) ν r s ω y i hy l H hu v hμs hνs K hdim S P A
  (fun z=>T*a z) N g b (fun z k=> ?_) L c o (fun z k ρ M=> ?_)
 ·rw[<- Finset.mul_sum] at I
  change T*(∑ z∈S,a z)<=B+R.natDegree*(T*(C*E)) at I
  rw[show R.natDegree*(T*(C*E))=T*(R.natDegree*C*E) by ring] at I
  by_contra hn
  have p:R.natDegree*C*E+1 <= ∑ z∈S,a z:=by omega
  have u:=Nat.mul_le_mul_left T p
  rw[Nat.mul_add,Nat.mul_one] at u
  omega
 ·have f:a z <= ∑ z∈S,a z:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) k
  have O:=Nat.mul_le_mul_left T f
  dsimp[m]
  omega
 ·have J:((T*(C*σ):ℕ):ℤ)-(T*(C*U):ℕ)=
    (T:ℤ)*C*((σ:ℤ)-U):=by push_cast;ring
  rw[J]
  exact hRX (axu R ω y (A z) w D) ((σ:ℤ)-U)
   C T (a z) ρ (V z k) (sub_pos.mpr (by exact_mod_cast x))
   G hT (h z k) M
def ccP(h d μ:ℕ):=2*h*d/μ+1
lemma leading(h d μ:ℕ)(e:0<h)(b:0<μ)(a:μ<=h):
  aG3 h d μ (ccP h d μ) (2*h)<2*h*(2*h-μ)*ccP h d μ:=by
 have c:2*h*d<μ*ccP h d μ:=Nat.lt_mul_div_succ _ b
 have f:=Nat.mul_lt_mul_of_pos_left c e
 have g:=congrArg (fun x=>h*x*ccP h d μ) (Nat.sub_add_cancel a)
 have j:=congrArg (fun x=>h*x*ccP h d μ) (Nat.sub_add_cancel (by omega:μ<=2*h))
 unfold aG3
 nlinarith only[f,g,j]
