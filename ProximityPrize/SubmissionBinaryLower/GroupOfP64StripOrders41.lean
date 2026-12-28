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
def zxL (s:ℕ) (u:ℕ × ℕ × ℕ):=(s-1-u.1,u.2)
def strip (s B μ:ℕ) (L:ℕ->ℕ):=
 (box B (fun b=> min s (b+μ)) L).image (zxL s)
theorem mem_strip (s B μ:ℕ) (L:ℕ->ℕ) (a b l:ℕ):
  (a,b,l)∈strip s B μ L↔a< s/\b< B/\l< L b/\s<=a+b+μ:=by
 rw[strip,Finset.mem_image]
 constructor
 ·rintro ⟨⟨a',b',l'⟩,hp,eq⟩
  simp only[zxL,Prod.mk.injEq] at eq
  rw[mem_box] at hp
  obtain ⟨rfl,rfl,rfl⟩:=eq
  omega
 ·rintro ⟨ha,hb,hl,hh⟩
  refine ⟨(s-1-a,b,l),?_,?_⟩
  ·rw[mem_box]
   omega
  ·simp only[zxL,Prod.mk.injEq]
   exact ⟨by omega,trivial⟩
theorem card_strip (s B μ:ℕ) (L:ℕ->ℕ):
  (strip s B μ L).card = ∑ b∈Finset.range B,min s (b+μ)*L b:=by
 rw[strip,Finset.card_image_of_injOn,card_box]
 rintro ⟨a,b,l⟩ ha ⟨a',b',l'⟩ hb he
 simp only[zxL,Prod.mk.injEq] at he ⊢
 simp only[Finset.mem_coe,mem_box] at ha hb
 omega
def wide (s h q e:ℕ):=strip s (s+h) 0 (fun b=> e+q*s+1-q*b)
def mult (s μ q d e:ℕ):=strip s s μ (fun b=> e+q*s+1-(d+q*b))
theorem mem_wide (s h q e a b l:ℕ):
  (a,b,l)∈wide s h q e↔(a,b,l)∈YNx s h q e/\s<=a+b:=by
 rw[wide,mem_strip,mem_broad]
 omega
theorem mem_mult (s μ q d e a b l:ℕ):
  (a,b,l)∈mult s μ q d e↔(a,b,l)∈YNp s q d e/\s<=a+b+μ:=by
 rw[mult,mem_strip,YNO]
 omega
theorem zxM (S:Tri) (s μ h q d e:ℕ) (hS:YNs μ S)
  (h0:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (hY:S.natDegree<=h) (hW:WtLE 0 q 1 d S):
  finrank F (LinearMap.range (phi S s h q e))+(mult s μ q d e).card<=(wide s h q e).card:=by
 let BT:=wide s h q e
 let MT:=mult s μ q d e
 have sub:MT ⊆ YNp s q d e:=by
  rintro ⟨a,b,l⟩ hp
  exact ((mem_mult s μ q d e a b l).mp hp).1
 have a9: ∀ p∈MT,p.1<s:=by
  rintro ⟨a,b,l⟩ hp
  exact ((YNO s q d e a b l).mp (sub hp)).1
 have a7: ∀ G∈supp (F:=F) MT,∀ a b l,
   a<s->c3 (S*G) a b l≠0->(a,b,l)∈BT:=by
  intro G hG a b l ha hn
  refine (mem_wide s h q e a b l).mpr
   ⟨YO6 S G s h q d e hY hW (supp_mono sub hG) a b l ha hn,?_⟩
  have hg:YNs (s-μ) G:=by
   intro i j ij
   ext k
   exact hG i j k (by rw[show MT=mult s μ q d e from rfl,mem_mult];omega)
  by_contra! h
  have zero:=YNZ hS hg a b (by omega)
  exact hn (by simp[c3,zero])
 have a8:=YO0 S s BT MT h0 a9 a7
 have hsub:LinearMap.range (YNt S BT MT)<=LinearMap.ker (YNv s S BT):=by
  rintro _ ⟨G,rfl⟩
  rw[LinearMap.mem_ker]
  change Ideal.Quotient.mkₐ F _ _=0
  rw[Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (YO1 S s BT MT a7 G)
 have hk:MT.card<=finrank F (LinearMap.ker (YNv s S BT)):=by
  rw[← YNJ (F:=F) MT,← LinearMap.finrank_range_of_inj a8]
  exact Submodule.finrank_mono hsub
 have hi:LinearMap.range (phi S s h q e)<=LinearMap.range (YNv s S BT):=by
  rintro _ ⟨G,rfl⟩
  refine ⟨⟨_,?_⟩,rfl⟩
  intro a b l hn
  by_cases ha:s<=a+b
  ·exact YNA G.1 s h q e G.2 a b l
    (fun hb=> hn ((mem_wide s h q e a b l).mpr ⟨hb,ha⟩))
  ·have ab: ¬ s<=b:=by omega
   simp[c3,Polynomial.coeff_X_pow_mul',ab]
 have hw:=LinearMap.finrank_range_add_finrank_ker (YNv s S BT)
 rw[YNJ] at hw
 exact (Nat.add_le_add (Submodule.finrank_mono hi) hk).trans hw.le
theorem split_wide (s h q e:ℕ):
  (wide s h q e).card =
   (∑ b∈Finset.range s,b*(e+q*s+1-q*b))+(YNn s h q e).card:=by
 rw[wide,card_strip,Finset.sum_range_add,card_input]
 congr 1
 ·apply Finset.sum_congr rfl
  intro b hb
  rw[add_zero,min_eq_right (Finset.mem_range.mp hb).le]
 ·apply Finset.sum_congr rfl
  intro b _
  rw[add_zero,min_eq_left (by omega:s<=s+b),Nat.mul_add]
  congr 1
  omega
theorem zxN (s μ h q d e:ℕ) (hm:μ<=s):
  (wide s h q e).card+(s-μ)*(μ*e)<=
   (mult s μ q d e).card+(YNn s h q e).card+s*(μ*d)+(s*s/2)*d:=by
 have bound: ∀ b∈Finset.range s,
   b*(e+q*s+1-q*b)+(if b< s-μ then μ*e else 0)<=
   min s (b+μ)*(e+q*s+1-(d+q*b))+(μ*d+b*d):=by
  intro b hb
  have le:=Nat.mul_le_mul_left q (Finset.mem_range.mp hb).le
  have hu:e+q*s+1-q*b<=(e+q*s+1-(d+q*b))+d:=by omega
  have he:e<=(e+q*s+1-(d+q*b))+d:=by omega
  have h1:=Nat.mul_le_mul_left b hu
  split_ifs with h
  ·rw[min_eq_right (by omega:b+μ<=s)]
   have h2:=Nat.mul_le_mul_left μ he
   nlinarith only[h1,h2]
  ·have h2:=Nat.mul_le_mul_right (e+q*s+1-(d+q*b)) (show b<=min s (b+μ) by
    have:=Finset.mem_range.mp hb
    omega)
   nlinarith only[h1,h2,Nat.zero_le (μ*d)]
 have hs:=Finset.sum_le_sum bound
 have cut:(Finset.range s).filter (fun b=> b< s-μ)=Finset.range (s-μ):=by
  ext b;simp only[Finset.mem_filter,Finset.mem_range];omega
 have hd:(∑ b∈Finset.range s,b)<=s*s/2:=by
  rw[Finset.sum_range_id]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
 have hd':=Nat.mul_le_mul_right d hd
 rw[Finset.sum_add_distrib,← Finset.sum_filter,cut,Finset.sum_add_distrib,Finset.sum_add_distrib,
  ← Finset.sum_mul] at hs
 simp only[Finset.sum_const,Finset.card_range,smul_eq_mul] at hs
 rw[← Finset.sum_mul] at hs
 rw[split_wide,mult,card_strip,← Nat.mul_assoc (s-μ)]
 omega
def upper (s h d μ e:ℕ):=
 s*(h-μ)*e+s*(h+μ*d)+μ*μ*e+(s*s/2)*d
theorem rank_upper (S:Tri) (s μ h q d e:ℕ) (hS:YNs μ S)
  (h0:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (hY:S.natDegree<=h) (hW:WtLE 0 q 1 d S) (hμh:μ<=h) (hμs:μ<=s):
  finrank F (LinearMap.range (phi S s h q e))<=upper s h d μ e:=by
 have hr:=zxM S s μ h q d e hS h0 hY hW
 have hc:=zxN s μ h q d e hμs
 have hi:=uAoM.YO7 s h q e
 have he:upper s h d μ e+(s-μ)*(μ*e) =
   s*h*(e+1)+s*(μ*d)+(s*s/2)*d:=by
  unfold upper
  have hh:=congrArg (fun x=> s*x*e) (Nat.sub_add_cancel hμh)
  have hs:=congrArg (fun x=> x*μ*e) (Nat.sub_add_cancel hμs)
  nlinarith only[hh,hs]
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
theorem uAd7 (R:Tri) (x:F) (y:F[X]) (D W q e h d s μ ν:ℕ)
  (R'':Polynomial (Polynomial F)) (hy:y.natDegree<=q)
  (hRμ:YQB R x y μ)
  (a7:(YQz R x y).map (Polynomial.constantCoeff (R:=Polynomial F)) =
   Polynomial.X^ν*R'')
  (hu:R''.coeff 0≠0) (hY:R.natDegree<=h) (hW:WtLE 0 q 1 d R)
  (hμh:μ<=h) (hμs:μ<=s) (_hνs:ν<=s) (_hqd:q*μ<=d)
  (hdim:upper s h d μ e<(auxiliary D W q e h).card):
  ∃ H:Tri,H≠0/\ucT.Weighted.ubm H D<=W/\
   H.natDegree<h/\WtLE 0 q 1 e H/\YNy R H x y s:=by
 classical
 let S:=YQz R x y
 let f:=(phi S s h q e).comp (restriction x y D W q e h s)
 have hr:=rank_upper S s μ h q d e hRμ (by rw[a7];exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (by intro h;simp[h] at hu))
  ((YNE R x y).trans hY) (uw4 R x y q d hW hy)
  hμh hμs
 have hf:finrank F (LinearMap.range f)<=upper s h d μ e:=
  (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans hr
 have hk:LinearMap.ker f ≠ ⊥ :=by
  intro hz
  have he:=f.finrank_range_add_finrank_ker
  rw[hz,finrank_bot,add_zero,YNJ] at he
  omega
 obtain ⟨H,hH,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
 have hn':H.1≠0:=fun hz=> hn (Subtype.ext hz)
 have hc:=YNM D W q e h hn' H.2
 refine ⟨H.1,hn',hc.1,hc.2.1,hc.2.2,YO9 R H.1 x y s ?_⟩
 have hm:(Polynomial.X:Tri)^s*cut (YNn s h q e) (YQz H.1 x y) ∈
   YNm s S:=by
  change Ideal.Quotient.mkₐ F _ _=0 at hH
  rw[Ideal.Quotient.mkₐ_eq_mk] at hH
  exact Ideal.Quotient.eq_zero_iff_mem.mp hH
 obtain ⟨A,hA⟩:=YNr s (YNn s h q e) (YQz H.1 x y)
  (YO8 x y D W q e h s hy H.1 H.2)
 have hd:YQz H.1 x y-cut (YNn s h q e) (YQz H.1 x y) ∈
   YNm s S:=by
  rw[hA]
  exact Ideal.mul_mem_right _ _ (YNR s S)
 have ht:=add_mem (Ideal.mul_mem_left _ ((Polynomial.X:Tri)^s) hd) hm
 simpa only [mul_sub,sub_add_cancel] using ht
theorem uAeo (R:Tri) (am:Irreducible R)
  (D w W q e d m s ν:ℕ) (av:wd R D<=w) (ab:WtLE 0 q 1 d R)
  (ω:ι ↪ F) (y:ι->F[X]) (i:ι) (hy:(y i).natDegree<=q)
  (R'':Polynomial (Polynomial F))
  (ap:(YQz R (ω i) (y i)).map (Polynomial.constantCoeff (R:=Polynomial F)) =
   Polynomial.X^ν*R'')
  (hu:R''.coeff 0≠0) (hμh:lineOrd R (ω i) (y i)<=R.natDegree)
  (hμs:lineOrd R (ω i) (y i)<=s) (hνs:ν<=s)
  (aq:q*lineOrd R (ω i) (y i)<=d)
  (ak:upper s R.natDegree d (lineOrd R (ω i) (y i)) e <
   (auxiliary D W q e R.natDegree).card)
  (S:Finset F) (P:F->F[X]) (A:F->Finset ι) (r:F->ℕ)
  (hP: ∀ z∈S,(P z).natDegree<=D)
  (a7: ∀ z∈S,triEval R z (P z)=0)
  (a9: ∀ z∈S,YN8 R (P z) z≠0)
  (hr: ∀ z∈S,r z<=m+1)
  (hμ: ∀ z∈S,∀ j∈A z,1<=lineOrd R (ω j) (y j))
  (a8: ∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)
  (aj: ∀ z∈S,(P z).eval (ω i)≠(y i).eval z)
  (hb: ∀ z∈S,∀ ρ < r z,
   2*(ρ:ℤ)*((w:ℤ)-D - ∑ j∈A z,((lineOrd R (ω j) (y j)-1:ℕ):ℤ)) <
    (s:ℤ)-W):
  ∑ z∈S,r z<=(R.natDegree-1)*d+R.natDegree*e:=by
 obtain ⟨H,hH,ao,ai,al,hflat⟩:=u9o.uAd7
  R (ω i) (y i) D W q e R.natDegree d s (lineOrd R (ω i) (y i)) ν R'' hy
  (YQJ R (ω i) (y i)) ap hu le_rfl ab hμh hμs hνs aq ak
 have hc:=uAoR.uAmZ R H am hH ai D w W d e m s av ao
  (uwg R q d ab) (uwg H q e al)
  ω y (fun j=> lineOrd R (ω j) (y j)) i hflat S P A r hP a7 a9 hr hμ
  (fun _ _ j _=> YQJ R (ω j) (y j)) a8 aj hb
 exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _)
def quad (h d μ E σ:ℕ):=2*σ*(h-μ)*E+d*σ*σ
def linear (h d μ E σ:ℕ):=2*(σ*(h+μ*d)+μ*μ*E)
theorem zxO (T h d μ E σ:ℕ):
  2*upper (T*σ) h d μ (T*E)<=T^2*quad h d μ E σ+T*linear h d μ E σ:=by
 have he:=Nat.mul_le_mul_right d (Nat.mul_div_le ((T*σ)*(T*σ)) 2)
 unfold upper quad linear
 nlinarith only[he]
theorem uAd8 (D q d h μ ν U E σ T₀:ℕ)
  (hU:0<U) (hE:0<E) (hσ:0<σ)
  (a9:quad h d μ E σ<2*h*U*E):
  ∃ T:ℕ,T₀<=T/\0<T/\μ<=T*σ/\ν<=T*σ /\
   upper (T*σ) h d μ (T*E) <
    (auxiliary D (T*U) q (T*E) h).card:=by
 let A:=quad h d μ E σ
 let B:=linear h d μ E σ
 let L:=2*h*U*E
 let K:=2*h*h*(D*E+q*U)
 have al:(A:ℤ)<L:=by exact_mod_cast a9
 obtain ⟨T,hT,ab,a7⟩:=urO.k3R A L (B+K) 0
  (T₀+h*D+q*h+μ+ν+1) al
 have aj:h*D<=T*U:=by
  have hm:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt hU)
  omega
 have ak:q*h<=T*E:=by
  have hm:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt hE)
  omega
 have hTs:T<=T*σ:=by simpa using Nat.mul_le_mul_left T (Nat.succ_le_of_lt hσ)
 have a8:2*(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ) =
   (T:ℤ)^2*L-T*K+2*q*(h:ℤ)^3*D:=by
  rw[Nat.cast_sub aj,Nat.cast_sub ak]
  dsimp[L,K]
  push_cast
  ring
 have ai:(upper (T*σ) h d μ (T*E):ℤ) <
   (h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ):=by
  have hu:=zxO T h d μ E σ
  have hw:(2:ℤ)*upper (T*σ) h d μ (T*E)<=(T:ℤ)^2*A+T*B:=by exact_mod_cast hu
  have hp:(0:ℤ)<=q*(h:ℤ)^3*D:=by positivity
  push_cast at a7
  nlinarith only[hw,a8,a7,hp]
 refine ⟨T,by omega,ab,by omega,by omega,?_⟩
 have hl:(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ)<=
   (auxiliary D (T*U) q (T*E) h).card:=by
  exact_mod_cast YNX D (T*U) q (T*E) h
 exact_mod_cast ai.trans_le hl
theorem uAQD (R:Tri) (ap:Irreducible R)
  (D w q d U E σ C ν:ℕ) (av:wd R D<=w) (aq:WtLE 0 q 1 d R)
  (ω:ι ↪ F) (y:ι->F[X]) (i:ι) (hy:(y i).natDegree<=q)
  (R'':Polynomial (Polynomial F))
  (aw:(YQz R (ω i) (y i)).map (Polynomial.constantCoeff (R:=Polynomial F)) =
   Polynomial.X^ν*R'')
  (hu:R''.coeff 0≠0) (hμh:lineOrd R (ω i) (y i)<=R.natDegree)
  (aA:q*lineOrd R (ω i) (y i)<=d)
  (hU:0<U) (hE:0<E) (hC:0<C) (hσU:U<σ)
  (ak:quad R.natDegree d (lineOrd R (ω i) (y i)) E σ <
   2*R.natDegree*U*E)
  (S:Finset F) (P:F->F[X]) (A:F->Finset ι) (a:F->ℕ)
  (hP: ∀ z∈S,(P z).natDegree<=D)
  (ai: ∀ z∈S,triEval R z (P z)=0)
  (a8: ∀ z∈S,YN8 R (P z) z≠0)
  (hμ: ∀ z∈S,∀ j∈A z,1<=lineOrd R (ω j) (y j))
  (a7: ∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)
  (am: ∀ z∈S,(P z).eval (ω i)≠(y i).eval z)
  (aj: ∀ z∈S,2*(a z:ℤ)*k3C R ω y (A z) w D<=C*((σ:ℤ)-U)):
  ∑ z∈S,a z<=R.natDegree*C*E:=by
 classical
 let μ:=lineOrd R (ω i) (y i)
 have ab:quad R.natDegree d μ (C*E) (C*σ) <
   2*R.natDegree*(C*U)*(C*E):=by
  have he:quad R.natDegree d μ (C*E) (C*σ) =
    C^2*quad R.natDegree d μ E σ:=by
   unfold quad
   ring
  rw[he]
  have hh:=Nat.mul_lt_mul_of_pos_left ak (show 0<C^2 by positivity)
  convert hh using 1<;>ring
 let B:=(R.natDegree-1)*d
 obtain ⟨T,hTB,hT,hμs,hνs,ao⟩:=uAd8 D q d R.natDegree μ ν
  (C*U) (C*E) (C*σ) (B+1) (Nat.mul_pos hC hU) (Nat.mul_pos hC hE)
  (Nat.mul_pos hC (by omega)) ab
 let m:=T * ∑ z∈S,a z
 have hN: ∀ z∈S,0<=k3C R ω y (A z) w D:=by
  intro z hz
  exact k3Q R (P z) z D w av (hP z hz) (a8 z hz) ω y (A z)
   (fun j=> lineOrd R (ω j) (y j)) (fun j _=> YQJ R (ω j) (y j)) (a7 z hz)
 have hc:=u9o.uAeo R ap D w (T*(C*U)) q (T*(C*E)) d m
  (T*(C*σ)) ν av aq ω y i hy R'' aw hu hμh hμs hνs aA ao S P A
  (fun z=> T*a z) hP ai a8 (fun z hz=> ?_) hμ a7 am (fun z hz ρ hρ=> ?_)
 ·rw[← Finset.mul_sum] at hc
  change T*(∑ z∈S,a z)<=B+R.natDegree*(T*(C*E)) at hc
  rw[show R.natDegree*(T*(C*E))=T*(R.natDegree*C*E) by ring] at hc
  by_contra hn
  have al:R.natDegree*C*E+1<= ∑ z∈S,a z:=by omega
  have hmul:=Nat.mul_le_mul_left T al
  rw[Nat.mul_add,Nat.mul_one] at hmul
  omega
 ·have a9:a z<= ∑ z∈S,a z:=Finset.single_le_sum (fun _ _=> Nat.zero_le _) hz
  have hh:=Nat.mul_le_mul_left T a9
  dsimp[m]
  omega
 ·have he:((T*(C*σ):ℕ):ℤ)-(T*(C*U):ℕ) =
    (T:ℤ)*C*((σ:ℤ)-U):=by push_cast;ring
  rw[he]
  exact k3S (k3C R ω y (A z) w D) ((σ:ℤ)-U)
   C T (a z) ρ (hN z hz) (sub_pos.mpr (by exact_mod_cast hσU))
   hC hT (aj z hz) hρ
def kZg (h d μ:ℕ):=2*h*d/μ+1
theorem leading (h d μ:ℕ) (hh:0<h) (hμ:0<μ) (hμh:μ<=h):
  quad h d μ (kZg h d μ) (2*h)<2*h*(2*h-μ)*kZg h d μ:=by
 have he:2*h*d<μ*kZg h d μ:=Nat.lt_mul_div_succ _ hμ
 have hm:=Nat.mul_lt_mul_of_pos_left he hh
 have ht:=congrArg (fun x=> h*x*kZg h d μ) (Nat.sub_add_cancel hμh)
 have hu:=congrArg (fun x=> h*x*kZg h d μ) (Nat.sub_add_cancel (by omega:μ<=2*h))
 unfold quad
 nlinarith only[hm,ht,hu]
