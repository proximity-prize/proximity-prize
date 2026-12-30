import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7All
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.u9o
section
open Polynomial ufW P64C7 u3d uwY uADV u9n uAY4 Module
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def flipA (s:ℕ)(u:ℕ × ℕ × ℕ):=(s-1-u.1,u.2)
def strip (s B μ:ℕ)(L:ℕ->ℕ):=
 (box B (fun b=> min s (b+μ)) L).image (flipA s)
lemma mem_strip (s B μ:ℕ)(L:ℕ->ℕ)(a b l:ℕ):
  (a,b,l)∈strip s B μ L↔a< s/\b< B/\l< L b/\s<= a+b+μ:=by
 rw[strip,Finset.mem_image];constructor
 .rintro ⟨⟨a',b',l'⟩,hp,eq⟩
  simp only[flipA,Prod.mk.injEq] at eq;rw[mem_box] at hp;obtain ⟨rfl,rfl,rfl⟩:=eq;omega
 .rintro ⟨ha,hb,hl,hh⟩
  refine ⟨(s-1-a,b,l),?_,?_⟩
  .rw[mem_box]
   omega
  .simp only[flipA,Prod.mk.injEq]
   exact ⟨by omega,trivial⟩
lemma card_strip (s B μ:ℕ)(L:ℕ->ℕ):
  (strip s B μ L).card = ∑ b∈Finset.range B,min s (b+μ)*L b:=by
 rw[strip,Finset.card_image_of_injOn,card_box];rintro ⟨a,b,l⟩ ha ⟨a',b',l'⟩ hb he;simp only[flipA,Prod.mk.injEq] at he ⊢;simp only[Finset.mem_coe,mem_box] at ha hb;omega
def wide (s h q e:ℕ):=strip s (s+h) 0 (fun b=> e+q*s+1-q*b)
def mult (s μ q d e:ℕ):=strip s s μ (fun b=> e+q*s+1-(d+q*b))
lemma mem_wide (s h q e a b l:ℕ):
  (a,b,l)∈wide s h q e↔(a,b,l)∈broadBox s h q e/\s<= a+b:=by
 rw[wide,mem_strip,mem_broad];omega
lemma mem_mult (s μ q d e a b l:ℕ):
  (a,b,l)∈mult s μ q d e↔(a,b,l)∈multiplesBox s q d e/\s<= a+b+μ:=by
 rw[mult,mem_strip,uAiQ];omega
lemma uDCa (S:Tri)(s μ h q d e:ℕ)(x:OrdAtLeast μ S)(h0:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (hY:S.natDegree<=h) (hW:WtLE 0 q 1 d S):
  finrank F (LinearMap.range (phi S s h q e))+(mult s μ q d e).card<=(wide s h q e).card:=by
 let f:=wide s h q e;let c:=mult s μ q d e
 have m:c ⊆ multiplesBox s q d e:=by
  rintro ⟨a,b,l⟩ hp;exact ((mem_mult s μ q d e a b l).mp hp).1
 have v: ∀ p∈c,p.1<s:=by
  rintro ⟨a,b,l⟩ hp;exact ((uAiQ s q d e a b l).mp (m hp)).1
 have g: ∀ G∈supp (F:=F) c,∀ a b l,
   a<s->c3 (S*G) a b l≠0->(a,b,l)∈f:=by
  intro G hG a b l ha hn
  refine (mem_wide s h q e a b l).mpr
   ⟨uDAH S G s h q d e hY hW (supp_mono m hG) a b l ha hn,?_⟩
  have y:OrdAtLeast (s-μ) G:=by
   intro i j ij;ext k;exact hG i j k (by rw[show c=mult s μ q d e from rfl,mem_mult];omega)
  by_contra! h
  have t:=uCcq x y a b (by omega)
  exact hn (by simp[c3,t])
 have o:=uCY2 S s f c h0 v g
 have r:LinearMap.range (multipleMap S f c)<=LinearMap.ker (quotientMap s S f):=by
  rintro _ ⟨G,rfl⟩;rw[LinearMap.mem_ker];change Ideal.Quotient.mkₐ F _ _=0;rw[Ideal.Quotient.mkₐ_eq_mk];exact Ideal.Quotient.eq_zero_iff_mem.mpr (uCY3 S s f c g G)
 have z:c.card<=finrank F (LinearMap.ker (quotientMap s S f)):=by
  rw[<- uAeY (F:=F) c,<- LinearMap.finrank_range_of_inj o];exact Submodule.finrank_mono r
 have hi:LinearMap.range (phi S s h q e)<=LinearMap.range (quotientMap s S f):=by
  rintro _ ⟨G,rfl⟩;refine ⟨⟨_,?_⟩,rfl⟩;intro a b l hn
  by_cases ha:s<= a+b
  .exact Vpow_support G.1 s h q e G.2 a b l
    (fun hb=> hn ((mem_wide s h q e a b l).mpr ⟨hb,ha⟩))
  .have w: ¬ s<=b:=by omega
   simp[c3,Polynomial.coeff_X_pow_mul',w]
 have n:=LinearMap.finrank_range_add_finrank_ker (quotientMap s S f);rw[uAeY] at n;exact (Nat.add_le_add (Submodule.finrank_mono hi) z).trans n.le
lemma split_wide (s h q e:ℕ):
  (wide s h q e).card =
   (∑ b∈Finset.range s,b*(e+q*s+1-q*b))+(inputBox s h q e).card:=by
 rw[wide,card_strip,Finset.sum_range_add,card_input];congr 1
 .apply Finset.sum_congr rfl
  intro b hb;rw[add_zero,min_eq_right (Finset.mem_range.mp hb).le]
 .apply Finset.sum_congr rfl
  intro b _;rw[add_zero,min_eq_left (by omega:s<= s+b),Nat.mul_add]
  congr 1;omega
lemma uDgo (s μ h q d e:ℕ)(i:μ<= s):
  (wide s h q e).card+(s-μ)*(μ*e) <=
   (mult s μ q d e).card+(inputBox s h q e).card+s*(μ*d)+(s*s/2)*d:=by
 have bound: ∀ b∈Finset.range s,
   b*(e+q*s+1-q*b)+(if b< s-μ then μ*e else 0) <=
   min s (b+μ)*(e+q*s+1-(d+q*b))+(μ*d+b*d):=by
  intro b hb;have le:=Nat.mul_le_mul_left q (Finset.mem_range.mp hb).le;have f:e+q*s+1-q*b<=(e+q*s+1-(d+q*b))+d:=by omega
  have he:e<=(e+q*s+1-(d+q*b))+d:=by omega
  have h1:=Nat.mul_le_mul_left b f;split_ifs with h
  .rw[min_eq_right (by omega:b+μ<= s)]
   have h2:=Nat.mul_le_mul_left μ he;nlinarith only[h1,h2]
  .have h2:=Nat.mul_le_mul_right (e+q*s+1-(d+q*b)) (show b<=min s (b+μ) by
    have:=Finset.mem_range.mp hb;omega)
   nlinarith only[h1,h2,Nat.zero_le (μ*d)]
 have a:=Finset.sum_le_sum bound
 have cut:(Finset.range s).filter (fun b=> b< s-μ)=Finset.range (s-μ):=by
  ext b;simp only[Finset.mem_filter,Finset.mem_range];omega
 have c:(∑ b∈Finset.range s,b)<=s*s/2:=by
  rw[Finset.sum_range_id];exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
 have g:=Nat.mul_le_mul_right d c
 rw[Finset.sum_add_distrib,<- Finset.sum_filter,cut,Finset.sum_add_distrib,Finset.sum_add_distrib,
  <- Finset.sum_mul] at a
 simp only[Finset.sum_const,Finset.card_range,smul_eq_mul] at a;rw[<- Finset.sum_mul] at a;rw[split_wide,mult,card_strip,<- Nat.mul_assoc (s-μ)];omega
def upper (s h d μ e:ℕ):=
 s*(h-μ)*e+s*(h+μ*d)+μ*μ*e+(s*s/2)*d
lemma rank_upper (S:Tri)(s μ h q d e:ℕ)(a:OrdAtLeast μ S)(h0:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (hY:S.natDegree<=h) (hW:WtLE 0 q 1 d S) (hμh:μ<=h) (hμs:μ<= s):
  finrank F (LinearMap.range (phi S s h q e))<=upper s h d μ e:=by
 have g:=uDCa S s μ h q d e a h0 hY hW;have f:=uDgo s μ h q d e hμs;have hi:=uAoM.uCOX s h q e
 have he:upper s h d μ e+(s-μ)*(μ*e) =
   s*h*(e+1)+s*(μ*d)+(s*s/2)*d:=by
  unfold upper;have b:=congrArg (fun x=> s*x*e) (Nat.sub_add_cancel hμh)
  have c:=congrArg (fun x=> x*μ*e) (Nat.sub_add_cancel hμs)
  nlinarith only[b,c]
 omega
end
section
open Polynomial ufW ucV ukO uAQ2 uAQ3
 upF uwY u9l uAY6 BCHKSSubstitutionVanish
 u9n u3d uADV Module ut7 umQ
variable {F ι:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
lemma uAd7 (R:Tri)(x:F)(y:F[X])(D W q e h d s μ ν:ℕ)(c:Polynomial (Polynomial F))(i:y.natDegree<=q)(j:OrdGE R x y μ)(k:(lineShift R x y).map (Polynomial.constantCoeff (R:=Polynomial F)) =
   Polynomial.X^ν*c)
  (hu:c.coeff 0≠0) (hY:R.natDegree<=h) (hW:WtLE 0 q 1 d R)
  (hμh:μ<=h) (hμs:μ<=s) (_hνs:ν<=s) (_hqd:q*μ<=d)
  (hdim:upper s h d μ e<(auxiliary D W q e h).card):
  ∃ H:Tri,H≠0/\ucT.Weighted.ubm H D<=W /\
   H.natDegree<h/\WtLE 0 q 1 e H/\Residual R H x y s:=by
 classical
 let S:=lineShift R x y;let f:=(phi S s h q e).comp (restriction x y D W q e h s)
 have n:=rank_upper S s μ h q d e j (by rw[k];exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (by intro h;simp[h] at hu))
  ((uAUj R x y).trans hY) (uw4 R x y q d hW i)
  hμh hμs
 have o:finrank F (LinearMap.range f)<=upper s h d μ e:=
  (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans n
 have l:LinearMap.ker f ≠ ⊥ :=by
  intro b;have he:=f.finrank_range_add_finrank_ker;rw[b,finrank_bot,add_zero,uAeY] at he;omega
 obtain ⟨H,hH,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot l;have g:H.1≠0:=fun b=> hn (Subtype.ext b)
 have a:=uAZr D W q e h g H.2;refine ⟨H.1,g,a.1,a.2.1,a.2.2,uDHf R H.1 x y s ?_⟩
 have m:(Polynomial.X:Tri)^s*cut (inputBox s h q e) (lineShift H.1 x y) ∈
   residualIdeal s S:=by
  change Ideal.Quotient.mkₐ F _ _=0 at hH;rw[Ideal.Quotient.mkₐ_eq_mk] at hH;exact Ideal.Quotient.eq_zero_iff_mem.mp hH
 obtain ⟨A,hA⟩:=U_pow_dvd_sub_cut s (inputBox s h q e) (lineShift H.1 x y)
  (uDLU x y D W q e h s i H.1 H.2)
 have hd:lineShift H.1 x y-cut (inputBox s h q e) (lineShift H.1 x y) ∈
   residualIdeal s S:=by
  rw[hA];exact Ideal.mul_mem_right _ _ (uBEn s S)
 have ht:=add_mem (Ideal.mul_mem_left _ ((Polynomial.X:Tri)^s) hd) m;simpa only [mul_sub,sub_add_cancel] using ht
lemma uAeo (R:Tri)(c:Irreducible R)(D w W q e d m s ν:ℕ)(g:wd R D<=w)(b:WtLE 0 q 1 d R)(ω:ι ↪ F)(y:ι->F[X])(i:ι)(h:(y i).natDegree<=q)(a:Polynomial (Polynomial F))(f:(lineShift R (ω i) (y i)).map (Polynomial.constantCoeff (R:=Polynomial F)) =
   Polynomial.X^ν*a)
  (hu:a.coeff 0≠0) (hμh:lineOrd R (ω i) (y i)<=R.natDegree)
  (hμs:lineOrd R (ω i) (y i)<=s) (hνs:ν<=s)
  (hqd:q*lineOrd R (ω i) (y i)<=d)
  (hdim:upper s R.natDegree d (lineOrd R (ω i) (y i)) e <
   (auxiliary D W q e R.natDegree).card)
  (S:Finset F) (P:F->F[X]) (A:F->Finset ι) (r:F->ℕ)
  (hP: ∀ z∈S,(P z).natDegree<=D)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hderiv: ∀ z∈S,derivativeAlong R (P z) z≠0)
  (hr: ∀ z∈S,r z<=m+1)
  (hμ: ∀ z∈S,∀ j∈A z,1<=lineOrd R (ω j) (y j))
  (hmatch: ∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)
  (hmiss: ∀ z∈S,(P z).eval (ω i)≠(y i).eval z)
  (hb: ∀ z∈S,∀ ρ < r z,
   2*(ρ:ℤ)*((w:ℤ)-D - ∑ j∈A z,((lineOrd R (ω j) (y j)-1:ℕ):ℤ)) <
    (s:ℤ)-W):
  ∑ z∈S,r z<=(R.natDegree-1)*d+R.natDegree*e:=by
 obtain ⟨H,hH,hHw,hHdeg,hHyz,hflat⟩:=u9o.uAd7
  R (ω i) (y i) D W q e R.natDegree d s (lineOrd R (ω i) (y i)) ν a h
  (uAGv R (ω i) (y i)) f hu le_rfl b hμh hμs hνs hqd hdim
 have hc:=uAoR.uAmZ R H c hH hHdeg D w W d e m s g hHw
  (uwg R q d b) (uwg H q e hHyz)
  ω y (fun j=> lineOrd R (ω j) (y j)) i hflat S P A r hP hcurve hderiv hr hμ
  (fun _ _ j _=> uAGv R (ω j) (y j)) hmatch hmiss hb
 exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _)
def quad (h d μ E σ:ℕ):=2*σ*(h-μ)*E+d*σ*σ
def linear (h d μ E σ:ℕ):=2*(σ*(h+μ*d)+μ*μ*E)
lemma uD0Z (T h d μ E σ:ℕ):
  2*upper (T*σ) h d μ (T*E)<=T^2*quad h d μ E σ+T*linear h d μ E σ:=by
 have he:=Nat.mul_le_mul_right d (Nat.mul_div_le ((T*σ)*(T*σ)) 2);unfold upper quad linear;nlinarith only[he]
lemma uAd8 (D q d h μ ν U E σ T₀:ℕ)(k:0<U)(j:0<E)(i:0<σ)(a:quad h d μ E σ<2*h*U*E):
  ∃ T:ℕ,T₀<=T/\0<T/\μ<=T*σ/\ν<=T*σ /\
   upper (T*σ) h d μ (T*E) <
    (auxiliary D (T*U) q (T*E) h).card:=by
 let A:=quad h d μ E σ;let B:=linear h d μ E σ;let L:=2*h*U*E;let K:=2*h*h*(D*E+q*U);have e:(A:ℤ)<L:=by exact_mod_cast a
 obtain ⟨T,hT,hTpos,hgap⟩:=urO.uAuZ A L (B+K) 0
  (T₀+h*D+q*h+μ+ν+1) e
 have g:h*D<=T*U:=by
  have l:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt k);omega
 have f:q*h<=T*E:=by
  have l:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt j);omega
 have p:T<=T*σ:=by simpa using Nat.mul_le_mul_left T (Nat.succ_le_of_lt i)
 have b:2*(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ) =
   (T:ℤ)^2*L-T*K+2*q*(h:ℤ)^3*D:=by
  rw[Nat.cast_sub g,Nat.cast_sub f];dsimp[L,K]
  push_cast
  ring
 have c:(upper (T*σ) h d μ (T*E):ℤ) <
   (h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ):=by
  have n:=uD0Z T h d μ E σ;have o:(2:ℤ)*upper (T*σ) h d μ (T*E)<=(T:ℤ)^2*A+T*B:=by exact_mod_cast n
  have m:(0:ℤ)<=q*(h:ℤ)^3*D:=by positivity
  push_cast at hgap
  nlinarith only[o,b,hgap,m]
 refine ⟨T,by omega,hTpos,by omega,by omega,?_⟩
 have hl:(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ) <=
   (auxiliary D (T*U) q (T*E) h).card:=by
  exact_mod_cast uAph D (T*U) q (T*E) h
 exact_mod_cast c.trans_le hl
lemma uAQD (R:Tri)(l:Irreducible R)(D w q d U E σ C ν:ℕ)(c:wd R D<=w)(k:WtLE 0 q 1 d R)(ω:ι ↪ F)(y:ι->F[X])(i:ι)(r:(y i).natDegree<=q)(b:Polynomial (Polynomial F))(o:(lineShift R (ω i) (y i)).map (Polynomial.constantCoeff (R:=Polynomial F)) =
   Polynomial.X^ν*b)
  (hu:b.coeff 0≠0) (hμh:lineOrd R (ω i) (y i)<=R.natDegree)
  (hqd:q*lineOrd R (ω i) (y i)<=d)
  (hU:0<U) (hE:0<E) (hC:0<C) (hσU:U<σ)
  (hlead:quad R.natDegree d (lineOrd R (ω i) (y i)) E σ <
   2*R.natDegree*U*E)
  (S:Finset F) (P:F->F[X]) (A:F->Finset ι) (a:F->ℕ)
  (hP: ∀ z∈S,(P z).natDegree<=D)
  (hcurve: ∀ z∈S,triEval R z (P z)=0)
  (hderiv: ∀ z∈S,derivativeAlong R (P z) z≠0)
  (hμ: ∀ z∈S,∀ j∈A z,1<=lineOrd R (ω j) (y j))
  (hmatch: ∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)
  (hmiss: ∀ z∈S,(P z).eval (ω i)≠(y i).eval z)
  (hslope: ∀ z∈S,2*(a z:ℤ)*normalDefect R ω y (A z) w D<=C*((σ:ℤ)-U)):
  ∑ z∈S,a z<=R.natDegree*C*E:=by
 classical
 let μ:=lineOrd R (ω i) (y i)
 have f:quad R.natDegree d μ (C*E) (C*σ) <
   2*R.natDegree*(C*U)*(C*E):=by
  have he:quad R.natDegree d μ (C*E) (C*σ) =
    C^2*quad R.natDegree d μ E σ:=by
   unfold quad;ring
  rw[he];have e:=Nat.mul_lt_mul_of_pos_left hlead (show 0<C^2 by positivity)
  convert e using 1<;>ring
 let B:=(R.natDegree-1)*d
 obtain ⟨T,hTB,hT,hμs,hνs,hdim⟩:=uAd8 D q d R.natDegree μ ν
  (C*U) (C*E) (C*σ) (B+1) (Nat.mul_pos hC hU) (Nat.mul_pos hC hE)
  (Nat.mul_pos hC (by omega)) f
 let m:=T * ∑ z∈S,a z
 have p: ∀ z∈S,0<=normalDefect R ω y (A z) w D:=by
  intro z hz
  exact uBAE R (P z) z D w c (hP z hz) (hderiv z hz) ω y (A z)
   (fun j=> lineOrd R (ω j) (y j)) (fun j _=> uAGv R (ω j) (y j)) (hmatch z hz)
 have hc:=u9o.uAeo R l D w (T*(C*U)) q (T*(C*E)) d m
  (T*(C*σ)) ν c k ω y i r b o hu hμh hμs hνs hqd hdim S P A
  (fun z=> T*a z) hP hcurve hderiv (fun z hz=> ?_) hμ hmatch hmiss (fun z hz ρ hρ=> ?_)
 .rw[<- Finset.mul_sum] at hc
  change T*(∑ z∈S,a z)<=B+R.natDegree*(T*(C*E)) at hc;rw[show R.natDegree*(T*(C*E))=T*(R.natDegree*C*E) by ring] at hc
  by_contra hn
  have h:R.natDegree*C*E+1 <= ∑ z∈S,a z:=by omega
  have n:=Nat.mul_le_mul_left T h;rw[Nat.mul_add,Nat.mul_one] at n;omega
 .have g:a z <= ∑ z∈S,a z:=Finset.single_le_sum (fun _ _=> Nat.zero_le _) hz
  have e:=Nat.mul_le_mul_left T g;dsimp[m];omega
 .have he:((T*(C*σ):ℕ):ℤ)-(T*(C*U):ℕ) =
    (T:ℤ)*C*((σ:ℤ)-U):=by push_cast;ring
  rw[he]
  exact uBFb (normalDefect R ω y (A z) w D) ((σ:ℤ)-U)
   C T (a z) ρ (p z hz) (sub_pos.mpr (by exact_mod_cast hσU))
   hC hT (hslope z hz) hρ
def missingE (h d μ:ℕ):=2*h*d/μ+1
lemma leading (h d μ:ℕ)(c:0<h)(b:0<μ)(a:μ<=h):
  quad h d μ (missingE h d μ) (2*h)<2*h*(2*h-μ)*missingE h d μ:=by
 have he:2*h*d<μ*missingE h d μ:=Nat.lt_mul_div_succ _ b;have e:=Nat.mul_lt_mul_of_pos_left he c;have f:=congrArg (fun x=> h*x*missingE h d μ) (Nat.sub_add_cancel a)
 have g:=congrArg (fun x=> h*x*missingE h d μ) (Nat.sub_add_cancel (by omega:μ<=2*h))
 unfold quad;nlinarith only[e,f,g]
