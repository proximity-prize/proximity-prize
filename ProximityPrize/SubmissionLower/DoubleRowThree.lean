import ProximityPrize.SubmissionLower.BevelSpan
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
section
noncomputable section
namespace aaa.bgm
section
set_option backward.isDefEq.respectTransparency false
open aaa.adI MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure bim(b u a w z m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:2≤z
 high:∃n,m≤n∧biy (a-b) (w-u) (z-2) n
 aKP:∀j≤b+u,
  cost a w z (m-e*j)≤δ+cost (a-b) (w-u) (z-2) (m-(e+1)*j)
variable{δ:ℕ}
theorem bim.fee[CharP k 2130706433](h:bim H.totalDegree (Raw.index H) a w z m e δ)
  (hh:H∈box k H.totalDegree (Raw.index H) 2)(hH:Atom R H)(hp:ajj α β H j)(d n:ℕ):
  finrank k ((awu k a w z d n).map
   (bmI H α β (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 have hh:=bmJ (H:=H) hh
  h.size h.width h.cap hp hb (show m-e*j-j≤t by omega)
  (awu k a w z d n) aGw
 have hl:=h.aKP j (aHV hH hp.divides)
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)
section
def bmL(pin msg:ι→k)(μ:ι→ℕ)(H:ahI k)(a w z d n:ℕ):Submodule k (ahI k) where
 carrier:={F | F∈awu k a w z d n∧aKr pin msg μ H F}
 zero_mem':=⟨zero_mem _,fun _=>⟨0,by rw[mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
 add_mem':=by
  rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
  refine⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
  obtain⟨F',hf⟩:=h₁ i
  obtain⟨G',hg⟩:=h₂ i
  use F'+G'
  rw[mul_add,add_sub_add_comm,map_add]
  exact dvd_add hf hg
 smul_mem':=by
  rintro c F ⟨hF,hh⟩
  refine⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
  obtain⟨G,hg⟩:=hh i
  use c•G
  rw[mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hg _
theorem bmH:F∈bmL pin msg μ H a w z d n↔
  F∈awu k a w z d n∧aKr pin msg μ H F:=Iff.rfl
theorem bmN:bmL pin msg μ H a w z d n≤awu k a w z d n:=
 fun _ hf=>hf.1
instance bmG:Module.Finite k (bmL pin msg μ H a w z d n):=
 Submodule.finiteDimensional_of_le bmN
variable[Fintype ι]
theorem bmM[CharP k 2130706433](h:bim H.totalDegree (Raw.index H) a w z m e δ)
  (hh:H∈box k H.totalDegree (Raw.index H) 2)(hH:Raw.Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  aFJ a w z d n≤262144*δ+finrank k (bmL pin msg (fun i=>m-e*μ i) H a w z d n):=by
 let f (i:ι):=bmI H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ bmO H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=awu k a w z d n)
  (W:=bmL pin msg (fun i=>m-e*μ i) H a w z d n) (P:=T) f (by
   intro F hF hh
   refine bmH.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=bmK.mp (hh i)
   exact⟨G,hg⟩)
 rw[aGy] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>h.fee hh hH (hp i) d n
end
end
section
set_option backward.isDefEq.respectTransparency false
open aaa.adI aaa.aab MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def fwa(k:Type)[Field k](l a w z:ℕ):=aab.ahN l (box k a w z)
theorem fv8:P∈fwa k l a w z↔
  P.natDegree≤l∧ ∀i,P.coeff i∈box k a w z:=ag5
theorem fxu:fwa k l a w z≤ahS k l a w:=
 afg le_rfl (fun _ h=>(bio.mp h).1)
theorem fxw(hF:F∈box k b u r)(hP:P∈fwa k l a w z):
  LC F*P∈fwa k l (b+a) (u+w) (r+z):=by
 obtain⟨hd,h⟩:=fv8.mp hP
 refine fv8.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact product hF (h i)
theorem fxv(D:Polynomial k)(hP:P∈fwa k l a w z):
  LC (cc D)*P∈fwa k l a w z:=by
 simpa only[zero_add] using fxw (aFK (a:=0) (w:=0) D) hP
theorem bno(hF:F∈box k a w z):LC F∈fwa k 0 a w z:=by
 refine fv8.mpr ⟨by simp,fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_C_zero];exact hF
 | succ i=>rw[Polynomial.coeff_C_succ];exact zero_mem _
theorem bnr(hP:P∈fwa k l a w z):P*LV∈fwa k (l+1) a w z:=by
 obtain⟨hd,hf⟩:=fv8.mp hP
 refine fv8.mpr ⟨(Polynomial.natDegree_mul_le).trans
  (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_mul_X_zero];exact zero_mem _
 | succ i=>rw[Polynomial.coeff_mul_X];exact hf i
theorem bnp(hP:P∈fwa k l a w z)(A B:Polynomial k):
  P*line A B∈fwa k (l+1) a w z:=by
 have h₁:=fxv A (bnr hP)
 have h₂:=fxv B hP
 rw[aab.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
 have h₃:fwa k l a w z≤fwa k (l+1) a w z:=afg (Nat.le_succ l) le_rfl
 exact Submodule.add_mem _ h₁ (h₃ h₂)
theorem bnq(hP:P∈fwa k l a w z)(A B:Polynomial k)(i:ℕ):
  P*line A B^i∈fwa k (l+i) a w z:=by
 induction i with
 | zero=>rwa[pow_zero,mul_one,add_zero]
 | succ i ih=>
  rw[pow_succ,←mul_assoc,←Nat.add_assoc]
  exact bnp ih A B
theorem bnn(hP:P∈fwa k l a w z)(A B C D:Polynomial k):
  polar l (line A B) (line C D) P∈fwa k l a w z:=by
 obtain⟨hd,hf⟩:=fv8.mp hP
 rw[aGN hd]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hx:=bnq (bnq (bno (hf i)) A B i) C D (l-i)
 rwa[zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx
theorem bic(A:ajz k)(P:ahJ k)(hp:P∈fwa k l a w z):
  A.swap l P∈fwa k l a w z:=
 bnn hp _ _ _ _
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem fxE(hP:P∈fwa k l a w z)(i:ℕ):
  abo tag z ((Polynomial.taylor (xx 0) P).coeff i):=by
 rw[Polynomial.taylor_coeff,Polynomial.eval_eq_sum,Polynomial.sum_def]
 apply abo.sum
 intro j _
 rw[Polynomial.hasseDeriv_coeff]
 have hf:=(bio.mp ((fv8.mp hP).2 (j+i))).2
 have hc:abo tag 0 (((j+i).choose i:ℕ):ahI k):=by
  rw[←map_natCast (MvPolynomial.C (σ:=Coord) (R:=Polynomial k))]
  exact abo.const _
 have hv:abo tag 0 (xx 0:ahI k):=abo.var 0
 exact((hc.mul hf).mul (hv.pow j)).mono (by omega)
theorem fxn(F:ahI k)(D:Polynomial k)(t:ℕ):
  cc D∣(xx 3:ahI k)^t*F↔cc D∣F:=by
 constructor
 · intro h
   rw[C_dvd_iff_dvd_coeff] at h ⊢
   intro x
   have hh:=h (Finsupp.single 3 t+x)
   rwa[MvPolynomial.X_pow_eq_monomial,coeff_monomial_mul,one_mul] at hh
 · intro hd;exact dvd_mul_of_dvd_right hd _
theorem fxt(S:ahJ k)(D:Polynomial k)(b t:ℕ):
  LC (xx 3^t)*S∈aHD D b↔S∈aHD D b:=by
 rw[aHE,aHE]
 simp only[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,
  ←map_pow,fxn]
theorem fxD(hP:P∈fwa k l a w z)
  (he:P-LC (xx 3^(z+1))*S∈aHD D b):P∈aHD D b:=by
 rw[aHE] at he ⊢
 intro i hi
 have hv:=he i hi
 rw[map_sub,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_sub,
  Polynomial.coeff_C_mul,←map_pow,C_dvd_iff_dvd_coeff] at hv
 rw[←map_pow,C_dvd_iff_dvd_coeff]
 intro x
 by_cases ht:x 3≤z
 · specialize hv x
   have hn:¬ Finsupp.single (3:Coord) (z+1)≤x:=by
    intro h
    have hh:=h 3
    simp only[Finsupp.single_eq_same] at hh
    omega
   rw[MvPolynomial.coeff_sub,X_pow_eq_monomial,coeff_monomial_mul',if_neg hn,sub_zero] at hv
   exact hv
 · have hh:x∉((Polynomial.taylor (xx 0) P).coeff i).support:=
    fun hx=>ht (by rw[←aem];exact fxE hP i x hx)
   rw[notMem_support_iff.mp hh]
   exact dvd_zero _
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
open aaa.Trim
theorem fxs(hx:x∈adI.entries a w z)(A:Polynomial k):
  MvPolynomial.monomial x A∈box k a w z:=by
 refine mem_box.mpr fun y hy=> ?_
 have he:y=x:=mem_singleton.mp (support_monomial_subset hy)
 rwa[he]
theorem fxy(ha:z≤a)(hw:3*z≤w)(hP:P∈ahS k l (a-z) (w-3*z)):
  LC (xx 3^z)*P∈ahS k l a w:=by
 have hx:Finsupp.single 3 z∈adI.entries z (3*z) (3*z):=by
  rw[entry,ad8,Finsupp.degree_single]
  norm_num[Finsupp.single_apply]
  omega
 have ht:(xx 3:ahI k)^z∈box k z (3*z) (3*z):=by
  rw[MvPolynomial.X_pow_eq_monomial]
  exact fxs hx _
 have hd:=aIN ht hP
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at hd
theorem fxm(hF:F∈box k a w z)(hi:i≤l):
  LC F*LV^i∈fwa k l a w z:=by
 have hh:LC F*LV^i∈fwa k (0+i) a w z:=by
  clear hi
  induction i with
  | zero=>rw[pow_zero,mul_one];exact bno hF
  | succ i ih=>
   rw[pow_succ,←mul_assoc,←Nat.add_assoc]
   exact bnr ih
 exact afg (by omega:0+i≤l) le_rfl hh
theorem fxr:fwa k l a w w=ahS k l a w:=rfl
def bGJ(k:Type)[Field k](l a w j:ℕ):Submodule k (ahJ k):=
 (ahS k l (a-j) (w-3*j)).map (LinearMap.mulLeft k (Polynomial.C ((MvPolynomial.X 3:ahI k)^j)))
theorem fxx(k:Type)[Field k](l:ℕ)(ha:z+1≤a)(hw:3*(z+1)≤w):
  ahS k l a w=fwa k l a w z⊔bGJ k l a w (z+1):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hd,hf⟩:=ahL.mp hP
   rw[P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
   refine Submodule.sum_mem _ fun i hi=> ?_
   have hi':=Nat.le_of_lt_succ (mem_range.mp hi)
   have hh:=hf i
   generalize P.coeff i=F at hh ⊢
   rw[F.as_sum,map_sum,sum_mul]
   refine Submodule.sum_mem _ fun x hx=> ?_
   obtain⟨hd',ho,_⟩:=entry.mp (mem_box.mp hh x hx)
   by_cases ht:x 3≤z
   · exact Submodule.mem_sup_left (fxm
      (fxs (entry.mpr ⟨hd',ho,ht⟩) _) hi')
   · apply Submodule.mem_sup_right
     let y:=Trim.fvT (z+1) x
     have hxy:Trim.fu2 (z+1) y=x:=Trim.fu5 x (by omega)
     have hy:y∈adI.entries (a-(z+1)) (w-3*(z+1)) (w-3*(z+1)):=by
      have h₁:=Trim.fu3 y (z+1)
      have h₂:=Trim.fu4 y (z+1)
      rw[hxy] at h₁ h₂
      have:=ad8 y
      rw[entry]
      omega
     refine⟨_,fxm (fxs hy (F.coeff x)) hi',?_⟩
     rw[LinearMap.mulLeft_apply,←mul_assoc,←Polynomial.C_mul,mul_comm ((MvPolynomial.X 3:ahI k)^(z+1)),←monomial_add_single]
     unfold Trim.fu2 at hxy
     rw[hxy]
 · refine sup_le fxu ?_
   rintro _ ⟨S,hS,rfl⟩
   exact fxy ha hw hS
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def fxz(D:Polynomial k)(l a w z b:ℕ):=
 (fwa k l a w z).map (aKk D b)
def fxo(D:Polynomial k)(l a w z b:ℕ):=
 (bGJ k l a w z).map (aKk D b)
theorem fxA:fxz D l a w z b≤aJO D l a w b:=
 Submodule.map_mono fxu
theorem fxp(ha:z≤a)(hw:3*z≤w):fxo D l a w z b≤aJO D l a w b:=by
 apply Submodule.map_mono
 rintro _ ⟨P,hP,rfl⟩
 exact fxy ha hw hP
theorem fxq(D:Polynomial k)(l a w z b:ℕ):
  finrank k (fxo D l a w z b)=finrank k (aJO D l (a-z) (w-3*z) b):=by
 let V:=ahS k l (a-z) (w-3*z)
 let θ:ahJ k →ₗ[k] ahJ k:=LinearMap.mulLeft k (LC (xx 3^z))
 let f:=aKk D b
 have h (S:ahJ k):(f.comp θ) S=0↔f S=0:=by
  change aKk D b (LC (xx 3^z)*S)=0↔aKk D b S=0
  exact aJR.trans ((fxt S D b z).trans aJR.symm)
 have he:=adI.aIX V (f.comp θ) f h
 rw[Submodule.map_comp] at he
 exact he
theorem fxC(D:Polynomial k)(l a w z b:ℕ):
  Disjoint (fxz D l a w z b) (fxo D l a w (z+1) b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨_,⟨S,hS,rfl⟩,he⟩
 rw[LinearMap.mulLeft_apply] at he
 rw[aJR]
 apply fxD (S:=S) hP
 rw[←aJR,map_sub,he,sub_self]
theorem fxB(hD:0<D.natDegree)(ha:z+1≤a)(hw:3*(z+1)≤w)(l b:ℕ):
  finrank k (aJO D l a w b)=finrank k (fxz D l a w z b) +
   finrank k (aJO D l (a-(z+1)) (w-3*(z+1)) b):=by
 haveI:Module.Finite k (aJO D l a w b):=aJT hD l a w b
 haveI:Module.Finite k (fxz D l a w z b):=
  Submodule.finiteDimensional_of_le fxA
 haveI:Module.Finite k (fxo D l a w (z+1) b):=
  Submodule.finiteDimensional_of_le (fxp ha hw)
 have hs:aJO D l a w b =
   fxz D l a w z b⊔fxo D l a w (z+1) b:=by
  rw[aJO,fxx k l ha hw,Submodule.map_sup];rfl
 rw[hs,aJe _ _ (fxC ..),fxq]
end
end
end aaa.bgm
end
end
section
noncomputable section
namespace aaa.bgm
section
set_option backward.isDefEq.respectTransparency false
open aaa.adI aaa.aab MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
open aaa.Biv
def mass(a w z:ℕ):=(adI.entries a w z).card
def fw6(a w z:ℕ):= ∑x∈adI.entries a w z,x.degree
def fw7(a w z:ℕ):= ∑x∈adI.entries a w z,(x 1+x 2+x 3)
def fxd(a w z:ℕ):=aGP a w-aGP (a-(z+1)) (w-3*(z+1))
structure ajh(a w z:ℕ):Prop where
 aTs:w≤a
 deep:3*(z+1)≤w
 proper:aGQ (a-(z+1)) (w-3*(z+1))≤aGQ a w
theorem ajh.small(h:ajh a w z):w-3*(z+1)≤a-(z+1):=by
 have:=h.aTs
 omega
theorem ajh.first(h:ajh a w z):z<a:=by
 have:=h.deep
 have:=h.aTs
 omega
theorem ajh.fxU(h:ajh a w z):
  aHc a w=mass a w z+aHc (a-(z+1)) (w-3*(z+1)):=by
 simpa only[sum_const,smul_eq_mul,mul_one,Nat.sub_sub,mass,aHc] using
  Trim.fvk (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega) h.first
   (fun _=>(1:ℕ))
theorem ajh.fxR(h:ajh a w z):
  aFP a w=fw6 a w z+(aFP (a-(z+1)) (w-3*(z+1)) +
   (z+1)*aHc (a-(z+1)) (w-3*(z+1))):=by
 rw[aFP,Trim.fvk (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega) h.first]
 simp only[Trim.fu3,sum_add_distrib,sum_const,smul_eq_mul,Nat.sub_sub,fw6,aFP,aHc]
 ring
theorem fxS(x:Shape)(j:ℕ):
  Trim.fu2 j x 1+Trim.fu2 j x 2+Trim.fu2 j x 3=x 1+x 2+x 3+j:=by
 rw[Trim.fvR]
 simp only[Trim.fu2,Finsupp.add_apply,Finsupp.single_apply]
 norm_num
 omega
theorem ajh.fxT(h:ajh a w z):
  aFV a w=fw7 a w z+(aFV (a-(z+1)) (w-3*(z+1)) +
   (z+1)*aHc (a-(z+1)) (w-3*(z+1))):=by
 rw[aFV,Trim.fvk (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega) h.first]
 simp only[fxS,sum_add_distrib,sum_const,smul_eq_mul,Nat.sub_sub,fw7,aFV,aHc]
 ring
theorem ajh.aJX(h:ajh a w z):
  aGP a w=fxd a w z+aGP (a-(z+1)) (w-3*(z+1)):=by
 rw[fxd,aGR h.aTs,aGR h.small,Nat.sub_add_cancel h.proper]
end
section
set_option backward.isDefEq.respectTransparency false
open aaa.adI aaa.aab MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
open aaa.Biv
theorem fxW(hD:0<D.natDegree)(h:ajh a w z)(ha:a≤b)(hb:b≤l):
  finrank k (fxz D l a w z b)+D.natDegree*((l+1)*fw6 a w z)=
   D.natDegree*((l+1)*(b*mass a w z+fw7 a w z)+fxd a w z):=by
 have hf:=aEI hD h.aTs ha hb
 have ht:=aEI hD h.small ((Nat.sub_le _ _).trans ha) hb
 rw[fxB hD h.first h.deep,h.fxR,h.fxU,h.fxT,h.aJX] at hf
 ring_nf at hf ht ⊢
 omega
def bju(a w z:ℕ):=
 aiJ a w-aiJ (a-(z+1)) (w-3*(z+1))
def bjs(a w z:ℕ):=
 aFQ a w-(aFQ (a-(z+1)) (w-3*(z+1)) +
  (z+1)*aiJ (a-(z+1)) (w-3*(z+1)))
def bjv(a w z:ℕ):=
 aFW a w-(aFW (a-(z+1)) (w-3*(z+1)) +
  (z+1)*aiJ (a-(z+1)) (w-3*(z+1)))
def bjg(a w z:ℕ):=
 aGQ a w-aGQ (a-(z+1)) (w-3*(z+1))
theorem ajh.bju(h:ajh a w z):mass a w z=bgm.bju a w z:=by
 rw[bgm.bju,←aGo h.aTs,←aGo h.small,h.fxU,Nat.add_sub_cancel]
theorem ajh.bjs(h:ajh a w z):fw6 a w z=bgm.bjs a w z:=by
 rw[bgm.bjs,←aFR h.aTs,←aFR h.small,←aGo h.small,h.fxR,Nat.add_sub_cancel]
theorem ajh.bjv(h:ajh a w z):fw7 a w z=bgm.bjv a w z:=by
 rw[bgm.bjv,←aFX h.aTs,←aFX h.small,←aGo h.small,h.fxT,Nat.add_sub_cancel]
theorem ajh.bjg(h:ajh a w z):fxd a w z=bgm.bjg a w z:=by
 rw[bgm.bjg,fxd,aGR h.aTs,aGR h.small]
theorem bnm(a w z d n:ℕ):
  n*mass a w z≤adI.aFJ a w z d n+d*fw6 a w z:=by
 rw[mass,mul_comm,←smul_eq_mul,←sum_const,adI.aFJ,fw6,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>by omega
theorem bnl(hn:d*a≤n)(w z:ℕ):
  n*mass a w z=adI.aFJ a w z d n+d*fw6 a w z:=by
 rw[mass,mul_comm,←smul_eq_mul,←sum_const,adI.aFJ,fw6,mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun x hx=>
  (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (adI.entry.mp hx).1).trans hn)).symm
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem bnw(hh:H∈box k c u 2)(hc:c≤a)(hu:u≤w)(hz:2≤z)
  (hP:P∈fwa k l (a-c) (w-u) (z-2)):LC H*P∈fwa k l a w z:=by
 have hx:=fxw hh hP
 rwa[Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz] at hx
theorem fxV:awu k a w z d n≤awu k a w w d n:=
 fun _ hf=>bld hf
def bnt(pin msg:ι→k)(μ:ι→ℕ)(H:ahI k)(D:Polynomial k)
  (π:ahJ k →ₗ[k] ahJ k)(l a w z d n:ℕ):=
 aKs (k:=k) (M:=ahJ k) (aHD D a)
  (fwa k l (a-H.totalDegree) (w-Raw.index H) (z-2))
  (aab.ahN l (bmL pin msg μ H a w z d n)) (LinearMap.mulLeft k (LC H)) π
theorem bnk:P∈bnt pin msg μ H D π l a w z d n↔
  P∈aab.ahN l (bmL pin msg μ H a w z d n) ∧
   ∃S∈fwa k l (a-H.totalDegree) (w-Raw.index H) (z-2),π P-LC H*S∈aHD D a:=by
 unfold bnt
 exact aKE (M:=ahJ k) (aHD D a)
  (fwa k l (a-H.totalDegree) (w-Raw.index H) (z-2))
  (aab.ahN l (bmL pin msg μ H a w z d n))
  (LinearMap.mulLeft k (LC H)) π P
theorem bgw:bnt pin msg μ H D π l a w z d n≤aab.ahN l (awu k a w z d n):=
 fun _ hp=>afg le_rfl bmN (bnk.mp hp).1
theorem bgx:bnt pin msg μ H D π l a w z d n≤aKo pin msg μ H D π l a w d n:=by
 intro P hp
 obtain⟨hP,S,hS,he⟩:=bnk.mp hp
 refine aKC.mpr ⟨afg le_rfl ?_ hP,S,fxu hS,he⟩
 intro F hF
 exact⟨fxV hF.1,hF.2⟩
instance bnu:Module.Finite k (bnt pin msg μ H D π l a w z d n):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=ahJ k) bgx
theorem fxX(hD:0<D.natDegree)(l a w z b:ℕ):
  Module.Finite k (fxz D l a w z b):=by
 haveI:=aJT hD l a w b
 exact Submodule.finiteDimensional_of_le (K:=k) fxA
theorem bnv(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)(hz:2≤z)
  (ht:H∈box k H.totalDegree (Raw.index H) 2)
  (hp:∀P∈fwa k l a w z,π P∈fwa k l a w z)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (bmL pin msg μ H a w z d n)+
    finrank k (fxz D l (a-H.totalDegree) (w-Raw.index H) (z-2) a) ≤
   finrank k (fxz D l a w z a)+finrank k (bnt pin msg μ H D π l a w z d n):=by
 have hs:= @aKt k _ (ahJ k) _ _ (fwa k l a w z) (aHD D a)
  (fwa k l (a-H.totalDegree) (w-Raw.index H) (z-2))
  (aab.ahN l (bmL pin msg μ H a w z d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (fxX hD l a w z a) (ahP (l:=l) (V:=bmL pin msg μ H a w z d n))
 have h₃:=h₂ (fun P hP=>hp P (afg le_rfl (bmN.trans aGw) hP))
 have h₄:=h₃ (fun P hP=>bnw ht ha hw hz hP)
 have h₅:=h₄ (fun P=>aJQ (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
 rw[←ahO]
 exact h₅
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def bip(l a w z b u n L h:ℕ):=
 (l+1)*(n*mass a w z+L*mass (a-b) (w-u) (z-2)+131071*fw6 (a-b) (w-u) (z-2)+
  h*fw7 (a-b) (w-u) (z-2))+h*fxd (a-b) (w-u) (z-2)
def biq(l a w z b u n h δ c:ℕ):=
 (l+1)*(n*mass (a-b) (w-u) (z-2)+131071*fw6 a w z+h*fw7 a w z+262144*δ+c)+h*fxd a w z
theorem bns{L:ℕ}(hn:L+131071*(a-b)≤n)(w z h:ℕ):
  (n+h*a)*mass (a-b) w z =
   aFJ (a-b) w z (131071+h) (n+h*a-L)+(131071+h)*fw6 (a-b) w z+L*mass (a-b) w z:=by
 have he:(131071+h)*(a-b)≤n+h*a-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h (Nat.sub_le a b)
  omega
 rw[←bnl he,←add_mul,Nat.sub_add_cancel (by omega)]
variable[Fintype ι][CharP k 2130706433]
theorem bgo(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:ajh a w z)(hw:ajh (a-H.totalDegree) (w-Raw.index H) (z-2))(hl:a≤l)
  (ht:H∈box k H.totalDegree (Raw.index H) 2)
  (hp:∀P∈fwa k l a w z,π P∈fwa k l a w z)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:bim H.totalDegree (Raw.index H) a w z m e δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:biq l a w z H.totalDegree (Raw.index H) n D.natDegree δ c <
   bip l a w z H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*aFJ (a-H.totalDegree) (w-Raw.index H) (z-2)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (bnt pin msg (fun i=>m-e*μ i) H D π l a w z (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=bnm a w z (131071+h) (n+h*a)
 have h₂:=bns hn (w-u) (z-2) h
 have h₃:=fxW hD ha le_rfl hl
 have h₄:=fxW hD hw (Nat.sub_le _ _) hl
 have h₅:=bmM hM ht hh hf hc (131071+h) (n+h*a)
 have h₆:=bnv hh hD hM.size hM.width hM.cap ht hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact aaa.aab.aKV (l+1) a n L h δ c _ _ _ _ _ _ (mass a w z) (mass (a-b) (w-u) (z-2))
  (fw6 a w z) (fw6 (a-b) (w-u) (z-2)) (fw7 a w z) (fw7 (a-b) (w-u) (z-2))
  (fxd a w z) (fxd (a-b) (w-u) (z-2)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def bgp{B:Type} [CommSemiring B](F:MvPolynomial Coord B):=weightedTotalDegree tag F
theorem bmU{B:Type} [CommSemiring B](F:MvPolynomial Coord B):
  bgp F=F.degreeOf 3:=by
 rw[bgp,weightedTotalDegree,degreeOf_eq_sup]
 simp only[aem]
theorem bmT:F∈box k a w z↔
  F.totalDegree≤a∧Raw.index F≤w∧bgp F≤z:=by
 rw[bio,aF7,bgp,weightedTotalDegree,Finset.sup_le_iff]
 exact and_assoc
def bmX(H:ahI k)(a w z d n:ℕ):=
 (awu k (a-H.totalDegree) (w-Raw.index H) (z-2) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)
instance bmZ:Module.Finite k (bmX H a w z d n):=by
 unfold bmX
 infer_instance
theorem bmY(H:ahI k)(a w z d n:ℕ):
  finrank k (bmX H a w z d n) ≤
   aFJ (a-H.totalDegree) (w-Raw.index H) (z-2) d (n-altitude d H):=by
 rw[←aGy k]
 exact Submodule.finrank_map_le ..
theorem bmV(ht:bgp H=2)(hF:F∈awu k a w z d n)(hd:H∣F):
  F∈bmX H a w z d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(aGA hn).mp hF
 rw[bmT,totalDegree_mul_of_isDomain h₁ h₂,aGc h₁ h₂,
  bmU,degreeOf_mul_eq h₁ h₂,←bmU H,←bmU G,ht] at hb
 rw[aFy h₁ h₂] at hh
 refine⟨G,(aGA (by omega)).mpr ⟨bmT.mpr ⟨by omega,by omega,by omega⟩,by omega⟩,rfl⟩
variable{V:Submodule k (ahJ k)}
theorem bmW(htop:bgp H=2)(hv:V≤aab.ahN l (awu k a w z d n))
  (hh:∀P∈axa V H l a w d n r,LC H∣P):
  finrank k (axa V H l a w d n r)≤(l+1)*aFJ (a-H.totalDegree)
   (w-Raw.index H) (z-2) d (n-Raw.altitude d H):=by
 have he:axa V H l a w d n r≤aab.ahN l (bmX H a w z d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=ag5.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact ag5.mpr ⟨hd,fun i=>bmV htop (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=ahJ k) he).trans ?_
 rw[ahO]
 exact Nat.mul_le_mul_left _ (bmY ..)
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{ρ:ahJ k→M}
 {V:Submodule k (ahJ k)}{aav:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{ajC bdr:ℕ→ℕ}
theorem bgu[Module.Finite k V](hz:faithful H E ρ)(htop:bgp H=2)(hv:V≤aab.ahN l (awu k a w z d n))
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*ajC t)
  (hV:∀P∈V,ρ P∈cap (w+1))
  (hg: ∑t∈range (w+1),ajC t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*aFJ (a-H.totalDegree) (w-Raw.index H)
   (z-2) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈aKz E ρ (axa V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (aKz E ρ (axa V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈axa V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>aLq hz (hx w le_rfl _ (aKv hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*ajC t) bdr r≤(l+1)*c:=by
  apply(aKu ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have hv':V≤aGB k l a w d n:=hv.trans (afg le_rfl fxV)
 have hb:=aKJ (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
  (aav:=due w (fun t=>(l+1)*ajC t) bdr) (m:=bdr w) hz
  (fun r _=>aKB h₀ hc hf hm hV hr r)
 rw[aKN hv'] at hb
 exact hp.not_ge (hb.trans (Nat.add_le_add hh (bmW htop hv hs)))
end
end
end aaa.bgm
end
end
section
section BevelShadow
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
def bmO(H:ahI k)(α β:k)(a w z q₀ L₀ m:ℕ):Submodule k (Image α m):=
 (frame k a w z q₀ L₀).map ((aFD α β m).comp (LinearMap.mulLeft k H))
def bmI(H:ahI k)(α β:k)(a w z q₀ L₀ m:ℕ):=
 (bmO H α β a w z q₀ L₀ m).mkQ.comp (aFD α β m)
theorem bmQ(hb:H∈frame k b u t₀ r₀ L₁)(ha:b≤a)(hw:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hL:L₁≤L₀):
  bmO H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m≤area α β a w z q₀ L₀ m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=product hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hL] at hg
theorem bmK:bmI H α β a w z q₀ L₀ m F=0↔
  ∃G∈frame k a w z q₀ L₀,aGg α^m∣aHn α β (F-H*G):=by
 rw[bmI,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←aHM,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←aHM,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩
theorem bmP(hp:ajj α β H j)(a w z q₀ L₀ m:ℕ):
  finrank k (bmO H α β a w z q₀ L₀ m)=finrank k (area α β a w z q₀ L₀ (m-j)):=by
 apply aIX
 intro F
 change aFD α β m (H*F)=0↔aFD α β (m-j) F=0
 rw[aHM,aHM,hp.cancel]
theorem bmJ[CharP k 2130706433](hb:H∈frame k b u t₀ r₀ L₁)(ha:b≤a)
  (hw:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hL:L₁≤L₀)(hp:ajj α β H j)(hB:aag.biy (a-b) (w-u) (z-t₀) (q₀-r₀) n)(hm:m-j≤n)
  (P:Submodule k (ahI k))(hP:P≤frame k a w z q₀ L₀):
  finrank k (P.map (bmI H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m))+aav (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j)
   ≤ aav a w z q₀ L₀ m:=by
 let f:=aFD α β m
 let V:=bmO H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m
 have hl:V≤(frame k a w z q₀ L₀).map f:=bmQ hb ha hw hz hr hL
 have h₁:Module.Finite k ((frame k a w z q₀ L₀).map f):=bmF
 have hg:=aHY _ f _ hl
 rw[show finrank k V=aav (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j) from
  (bmP hp _ _ _ _ _ m).trans (rank hB hm α β _)] at hg
 have h₂:Module.Finite k ((frame k a w z q₀ L₀).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (bmE ..)
end aaa.adH
end
end
end BevelShadow
section BevelReserve
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
def volume(a w z q₀ L₀ d n:ℕ):=
 ∑x∈tiles a w z q₀ L₀,(n-d*x.degree)
def atj(k:Type)[Field k](a w l q₀ L₀ d n:ℕ):=
 aG5 k (tiles a w l q₀ L₀) (fun x=>n-d*x.degree)
instance bmR:Module.Finite k (atj k a w l q₀ L₀ d n):=aHg
theorem bln(k:Type)[Field k](a w l q₀ L₀ d n:ℕ):
  finrank k (atj k a w l q₀ L₀ d n)=volume a w l q₀ L₀ d n:=aG6 ..
theorem blq:F∈atj k a w l q₀ L₀ d n↔
  ∀x∈F.support,x∈tiles a w l q₀ L₀∧(F.coeff x).natDegree+d*x.degree<n:=by
 rw[atj,aG7]
 exact forall_congr' fun x=>forall_congr' fun _=>and_congr_right' (by omega)
theorem bgv:atj k a w l q₀ L₀ d n≤frame k a w l q₀ L₀:=
 fun _ hF=>bk3.mpr fun x hx=>(blq.mp hF x hx).1
theorem bmS(hn:0<n):
  F∈atj k a w z q₀ L₀ d n↔F∈frame k a w z q₀ L₀∧altitude d F<n:=by
 constructor
 · intro h
   refine⟨bgv h,?_⟩
   have he:altitude d F≤n-1:=by
    refine aFw.mpr fun x hx=> ?_
    have:=(blq.mp h x hx).2
    omega
   omega
 rintro ⟨h₁,h₂⟩
 exact blq.mpr fun x hx=>⟨bk3.mp h₁ x hx,(af6 d F x hx).trans_lt h₂⟩
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure bim(b u a w z q₀ L₀ t₀ r₀ L₁ m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 aOt:L₁≤L₀
 high:∃n,m≤n∧aag.biy (a-b) (w-u) (z-t₀) (q₀-r₀) n
  /-- The shadow for a given contact order may be computed in a larger frame. -/
 aKP:∀j≤b+u, ∃U,L₀≤U ∧
  aav a w z q₀ U (m-e*j)≤δ+aav (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (m-(e+1)*j)
variable{δ:ℕ}
theorem bim.fee[CharP k 2130706433](h:bim H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Atom R H)(hp:ajj α β H j)(d n:ℕ):
  ∃B,finrank k ((atj k a w z q₀ L₀ d n).map
   (bmI H α β (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) B (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 obtain⟨U,hu,hl⟩:=h.aKP j (aHV hH hp.divides)
 have he:atj k a w z q₀ L₀ d n≤frame k a w z q₀ U:=by
  intro F hF
  obtain⟨hs,hx⟩:=bio.mp (bgv hF)
  exact bio.mpr ⟨hs,abo.mono hx hu⟩
 refine⟨U-L₁,?_⟩
 have hh:=bmJ (H:=H) hh
  h.size h.width h.cap h.joint (h.aOt.trans hu) hp hb (show m-e*j-j≤t by omega)
  (atj k a w z q₀ L₀ d n) he
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)
section
def bmL(pin msg:ι→k)(μ:ι→ℕ)(H:ahI k)(a w z q₀ L₀ d n:ℕ):Submodule k (ahI k) where
 carrier:={F | F∈atj k a w z q₀ L₀ d n∧aKr pin msg μ H F}
 zero_mem':=⟨zero_mem _,fun _=>⟨0,by rw[mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
 add_mem':=by
  rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
  refine⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
  obtain⟨F',hf⟩:=h₁ i
  obtain⟨G',hg⟩:=h₂ i
  use F'+G'
  rw[mul_add,add_sub_add_comm,map_add]
  exact dvd_add hf hg
 smul_mem':=by
  rintro c F ⟨hF,hh⟩
  refine⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
  obtain⟨G,hg⟩:=hh i
  use c•G
  rw[mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hg _
theorem bmH:F∈bmL pin msg μ H a w z q₀ L₀ d n↔
  F∈atj k a w z q₀ L₀ d n∧aKr pin msg μ H F:=Iff.rfl
theorem bmN:bmL pin msg μ H a w z q₀ L₀ d n≤atj k a w z q₀ L₀ d n:=
 fun _ hf=>hf.1
instance bmG:Module.Finite k (bmL pin msg μ H a w z q₀ L₀ d n):=
 Submodule.finiteDimensional_of_le bmN
variable[Fintype ι]
theorem bmM[CharP k 2130706433](h:bim H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (bmL pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n):=by
 choose B hB using fun i=>h.fee hh hH (hp i) d n
 let f (i:ι):=bmI H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ bmO H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=atj k a w z q₀ L₀ d n)
  (W:=bmL pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine bmH.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=bmK.mp (hh i)
   exact⟨G,hg⟩)
 rw[bln] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>hB i
end
end aaa.adH
end
end
end BevelReserve
end
section
section BevelPile
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def count(a w z q₀ L₀:ℕ):=(tiles a w z q₀ L₀).card
def bgs(k:Type)[Field k](l a w z q₀ L₀:ℕ):=aab.ahN l (frame k a w z q₀ L₀)
def stack(k:Type)[Field k](l a w z q₀ L₀ h:ℕ):=aab.ahN l (atj k a w z q₀ L₀ 0 h)
theorem bk1:P∈bgs k l a w z q₀ L₀↔P.natDegree≤l∧ ∀i,P.coeff i∈frame k a w z q₀ L₀:=
 ag5
theorem bk2:P∈stack k l a w z q₀ L₀ h↔P.natDegree≤l∧ ∀i,P.coeff i∈atj k a w z q₀ L₀ 0 h:=
 ag5
theorem blm:stack k l a w z q₀ L₀ h≤bgs k l a w z q₀ L₀:=afg le_rfl bgv
theorem blp:atj k a w z q₀ L₀ d n≤awu k a w w d n:=by
 intro F hf
 refine aag.bld (q₀:=q₀) (z:=z) (aG7.mpr fun x hx=>⟨?_,(aG7.mp hf x hx).2⟩)
 exact(mem_filter.mp (aG7.mp hf x hx).1).1
theorem bll:stack k l a w z q₀ L₀ h≤aBV k l a w h:=afg le_rfl blp
theorem bgt:bgs k l a w z q₀ L₀≤ahS k l a w:=
 afg le_rfl (fun _ hf=>(bgm.bio.mp (aag.bio.mp (bio.mp hf).1).1).1)
instance bkZ:Module.Finite k (stack k l a w z q₀ L₀ h):=
 Submodule.finiteDimensional_of_le bll
theorem blj(k:Type)[Field k](l a w z q₀ L₀ h:ℕ):
  finrank k (stack k l a w z q₀ L₀ h)=(l+1)*(h*count a w z q₀ L₀):=by
 rw[stack,ahO,bln,volume]
 simp[count,smul_eq_mul,mul_comm]
theorem bkO(ha:a≤b)(hs:L₀≤L₁):
  frame k a w z q₀ L₀≤frame k b w z q₀ L₁:=by
 intro F hF
 refine bk3.mpr fun x hx=> ?_
 have h:=bk3.mp hF x hx
 rw[afH] at h ⊢
 omega
theorem bli(hF:F∈frame k b u r r₀ L₁)(hP:P∈bgs k l a w z q₀ L₀):
  LC F*P∈bgs k l (b+a) (u+w) (r+z) (r₀+q₀) (L₁+L₀):=by
 obtain⟨hd,h⟩:=bk1.mp hP
 refine bk1.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact product hF (h i)
theorem blh(D:Polynomial k)(hP:P∈bgs k l a w z q₀ L₀):
  LC (cc D)*P∈bgs k l a w z q₀ L₀:=by
 have hc:cc D∈frame k 0 0 0 0 0:=bio.mpr ⟨aag.bio.mpr ⟨aFK D,abo.const _⟩,abo.const _⟩
 simpa only[zero_add] using bli hc hP
theorem thin(hh:0<h):
  F∈atj k a w z q₀ L₀ 0 h↔F∈frame k a w z q₀ L₀∧ ∀x,(F.coeff x).natDegree<h:=by
 constructor
 · intro hF
   refine⟨bgv hF,fun x=> ?_⟩
   by_cases hx:x∈F.support
   · simpa only[zero_mul,add_zero] using (blq.mp hF _ hx).2
   rw[MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
   exact hh
 rintro ⟨hF,hg⟩
 exact blq.mpr fun x hx=>⟨bk3.mp hF x hx,by simpa using hg x⟩
theorem bk4(f:Polynomial k→ Polynomial k)(hf:f 0=0)
  (hF:F∈frame k a w z q₀ L₀):aIU f F∈frame k a w z q₀ L₀:=by
 refine bk3.mpr fun x hx=>bk3.mp hF x ?_
 by_contra he
 exact mem_support_iff.mp hx (by rw[aIW f hf,notMem_support_iff.mp he,hf])
theorem bkQ(hD:0<D.natDegree)(hF:F∈frame k a w z q₀ L₀):
  ∃G∈atj k a w z q₀ L₀ 0 D.natDegree,∃R∈frame k a w z q₀ L₀,F=G+cc D*R:=by
 have hd:(0:Polynomial k)%D=0:=by simp
 have hq:(0:Polynomial k)/D=0:=by simp
 refine⟨aIU (· % D) F,(thin hD).mpr ⟨bk4 _ hd hF,fun x=> ?_⟩,
  aIU (· / D) F,bk4 _ hq hF,?_⟩
 · rw[aIW _ hd]
   exact Polynomial.natDegree_mod_lt _ hD.ne'
 ext x:1
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,aIW _ hd,aIW _ hq]
 exact(EuclideanDomain.mod_add_div _ _).symm
theorem bkR(hD:0<D.natDegree)(hP:P∈bgs k l a w z q₀ L₀):
  ∃Q∈stack k l a w z q₀ L₀ D.natDegree,∃S∈bgs k l a w z q₀ L₀,P=Q+LC (cc D)*S:=by
 obtain⟨hd,h⟩:=bk1.mp hP
 have hp (i:Fin (l+1)):=bkQ hD (h i.val)
 choose G hG R hR he using hp
 let v (i:Fin (l+1)):atj k a w z q₀ L₀ 0 D.natDegree:=⟨G i,hG i⟩
 let rows₀ (i:Fin (l+1)):frame k a w z q₀ L₀:=⟨R i,hR i⟩
 refine⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_add,Polynomial.coeff_C_mul]
 rcases lt_or_ge i (l+1) with hi|hi
 · rw[aHR v hi,aHR rows₀ hi]
   exact he ⟨i,hi⟩
 rw[aHQ v hi,aHQ rows₀ hi,mul_zero,add_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
end aaa.adH
end
end
end BevelPile
section BevelTangent
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem bk0:xx 0∈frame k 1 0 0 0 1:=by
 refine bk3.mpr fun x hx=> ?_
 rw[MvPolynomial.support_X,mem_singleton] at hx
 subst x
 rw[afH,ad8,adW]
 simp[Finsupp.single_apply]
theorem bk7(hh:0<h)(hF:F∈atj k a w z q₀ L₀ 0 h):
  xx 0*F∈atj k (a+1) w z q₀ (L₀+1) 0 h:=by
 obtain⟨hb,hf⟩:=(thin hh).mp hF
 refine(thin hh).mpr ⟨?_,?_⟩
 · simpa only[zero_add,add_comm 1] using product bk0 hb
 rw[mul_comm]
 exact Light.aJz hh hf _
theorem bkT(hh:0<h)(hF:xx 0*F∈atj k a w z q₀ L₀ 0 h):
  F∈atj k (a-1) w z q₀ (L₀-1) 0 h∧(a=0→F=0):=by
 have ht:=aab.aJm hh (blp hF)
 refine⟨blq.mpr fun x hx=> ?_,ht.2⟩
 have hz:Finsupp.single (0:Coord) 1+x∈(xx 0*F).support:=by
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
  exact MvPolynomial.mem_support_iff.mp hx
 have he:=(blq.mp hF _ hz).1
 rw[afH,adW] at he
 have hx':=(aGx.mp ht.1 x hx)
 have hy:=entry.mp hx'.1
 simp only[Finsupp.add_apply,Finsupp.single_apply] at he
 norm_num at he
 exact⟨afH.mpr ⟨hy.1,hy.2.1,by omega,by omega,by rw[adW];omega⟩,hx'.2⟩
theorem blr(ha:a≤b)(hs:L₀≤L₁):atj k a w z q₀ L₀ 0 h≤atj k b w z q₀ L₁ 0 h:=by
 intro F hF
 refine blq.mpr fun x hx=>⟨?_,(blq.mp hF x hx).2⟩
 exact bk3.mp (bkO ha hs (bgv hF)) x hx
theorem bk9(hh:0<h)(hP:P∈stack k l a w z q₀ L₀ h):
  tangent k*P∈stack k (l+1) (a+1) w z q₀ (L₀+1) h:=by
 obtain⟨hd,hc⟩:=bk2.mp hP
 refine bk2.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[aKh]
   omega
 rw[aKg]
 refine Submodule.sub_mem _ ?_ (bk7 hh (hc i))
 cases i with
 | zero=>rw[Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
 | succ i=>rw[Polynomial.coeff_X_mul];exact blr (Nat.le_succ _) (Nat.le_succ _) (hc i)
theorem bkU(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ L₀ h)(i:ℕ):
  P.coeff i∈atj k (a-1) w z q₀ (L₀-1) 0 h∧(a=0→ P.coeff i=0):=by
 induction i with
 | zero=>
  apply bkT hh
  have he:=(bk2.mp hP).2 0
  rw[aKg,Polynomial.coeff_X_mul_zero,zero_sub] at he
  exact(Submodule.neg_mem_iff _).mp he
 | succ i ih=>
  apply bkT hh
  have he:=(bk2.mp hP).2 (i+1)
  rw[aKg,Polynomial.coeff_X_mul] at he
  exact(Submodule.sub_mem_iff_right _ (blr (Nat.sub_le _ _) (Nat.sub_le _ _) ih.1)).mp he
theorem drop_one(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ L₀ h):
  P∈stack k (l-1) (a-1) w z q₀ (L₀-1) h∧(a=0→ P=0):=by
 refine⟨bk2.mpr ⟨?_,fun i=>(bkU hh hP i).1⟩,fun ha=> ?_⟩
 · by_cases he:P=0
   · rw[he,Polynomial.natDegree_zero];omega
   have hd:=(bk2.mp hP).1
   rw[Polynomial.natDegree_mul (aKi _) he,aKh] at hd
   omega
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(bkU hh hP i).2 ha
theorem bk8(hh:0<h)(hP:P∈stack k l a w z q₀ L₀ h)(b:ℕ):
  tangent k^b*P∈stack k (l+b) (a+b) w z q₀ (L₀+b) h:=by
 induction b with
 | zero=>simpa only[pow_zero,one_mul,add_zero] using hP
 | succ b ih=>
  rw[pow_succ',mul_assoc]
  exact bk9 hh ih
theorem bkV(hh:0<h)(hP:tangent k^b*P∈stack k l a w z q₀ L₀ h):
  P∈stack k (l-b) (a-b) w z q₀ (L₀-b) h∧(a<b→ P=0):=by
 induction b generalizing l a L₀ with
 | zero=>
  rw[pow_zero,one_mul] at hP
  exact⟨hP,by omega⟩
 | succ b ih=>
  rw[pow_succ',mul_assoc] at hP
  obtain⟨hq,he⟩:=drop_one hh hP
  obtain⟨hs,hz⟩:=ih hq
  simp only[Nat.sub_sub,add_comm 1] at hs
  refine⟨hs,fun ha=> ?_⟩
  by_cases h₀:a=0
  · exact(mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (aKi k))
  exact hz (by omega)
def blf(k:Type)[Field k](l a w z q₀ L₀ h b:ℕ):=
 if b≤a then stack k (l-b) (a-b) w z q₀ (L₀-b) h else ⊥
theorem blg(hD:0<D.natDegree)(hl:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  stack k l a w z q₀ L₀ D.natDegree⊓aHD D b =
   (blf k l a w z q₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k^b)):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hp,he⟩:=Submodule.mem_inf.mp hP
   obtain⟨Q,rfl⟩:=(aJ4 hD (bll hp)).mp he
   refine⟨Q,?_,rfl⟩
   obtain⟨hq,hz⟩:=bkV hD hp
   rw[blf]
   split
   · exact hq
   change Q=0
   exact hz (by omega)
 rintro _ ⟨P,hP,rfl⟩
 change tangent k^b*P∈_
 refine Submodule.mem_inf.mpr ⟨?_,aJb D b P⟩
 rw[blf] at hP
 split at hP
 · rename_i ha
   have hh:=bk8 hD hP b
   rwa[Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hs)] at hh
 change P=0 at hP
 rw[hP,mul_zero]
 exact Submodule.zero_mem _
end aaa.adH
end
end
end BevelTangent
section BevelDepth
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def bjw(D:Polynomial k)(l a w z q₀ L₀ b:ℕ):=
 (bgs k l a w z q₀ L₀).map (aKk D b)
def bls(D:Polynomial k)(l a w z q₀ L₀ b:ℕ):=
 (stack k l a w z q₀ L₀ D.natDegree).map (aKk D b)
def bkW(D:Polynomial k)(l a w z q₀ L₀ b:ℕ):=
 (bgs k l a w z q₀ L₀).map (aJu D b)
theorem decompose(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  bjw D l a w z q₀ L₀ b=bls D l a w z q₀ L₀ b⊔bkW D l a w z q₀ L₀ b:=by
 apply le_antisymm
 · rintro _ ⟨P,hP,rfl⟩
   obtain⟨Q,hQ,S,hS,rfl⟩:=bkR hD hP
   rw[map_add]
   exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
 refine sup_le (Submodule.map_mono blm) ?_
 rintro _ ⟨P,hP,rfl⟩
 exact⟨_,blh D hP,rfl⟩
theorem disjoint(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  Disjoint (bls D l a w z q₀ L₀ b) (bkW D l a w z q₀ L₀ b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
 rw[lift_apply] at he
 rw[aJR]
 apply aJV (Q:=Q) hD (bll hP)
 rw[←aJR,map_sub,he,sub_self]
instance blu:Module.Finite k (bls D l a w z q₀ L₀ b):=by
 unfold bls
 infer_instance
def aBj(l a w z q₀ L₀ b:ℕ):=
 if b≤a then (l-b+1)*count (a-b) w z q₀ (L₀-b) else 0
theorem bkX(hn:D≠0)(ih:Module.Finite k (bjw D l a w z q₀ L₀ b)):
  Module.Finite k (bkW D l a w z q₀ L₀ (b+1)):=by
 have hs:= @aJ7 k _ (ahJ k) _ _ (bgs k l a w z q₀ L₀) (aHD D (b+1)) (aHD D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>aIE (b:=b) (P:=x) hn)
 have ht:=hp ih
 exact ht
theorem bkY(hn:D≠0)(l a w z q₀ L₀ b:ℕ):
  finrank k (bkW D l a w z q₀ L₀ (b+1))=finrank k (bjw D l a w z q₀ L₀ b):=by
 have hs:= @aJ8 k _ (ahJ k) _ _ (bgs k l a w z q₀ L₀) (aHD D (b+1)) (aHD D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>aIE (b:=b) (P:=x) hn)
 exact hp
theorem bkN(D:Polynomial k)(l a w z q₀ L₀:ℕ):bjw D l a w z q₀ L₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨P,hP,rfl⟩
 rw[Submodule.mem_bot,aJR,aIF]
 exact Submodule.mem_top
theorem bkM(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  Module.Finite k (bjw D l a w z q₀ L₀ b):=by
 induction b with
 | zero=>rw[bkN];infer_instance
 | succ b ih=>
  have hn:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
  have ht:Module.Finite k (bkW D l a w z q₀ L₀ (b+1)):=
   bkX hn ih
  rw[decompose hD]
  exact finite_sup (bls D l a w z q₀ L₀ (b+1)) (bkW D l a w z q₀ L₀ (b+1)) blu ht
theorem blc(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  finrank k (bjw D l a w z q₀ L₀ (b+1))=
   finrank k (bls D l a w z q₀ L₀ (b+1))+finrank k (bjw D l a w z q₀ L₀ b):=by
 have hn:=Polynomial.ne_zero_of_natDegree_gt hD
 have hi:=bkM hD l a w z q₀ L₀ b
 have ht:Module.Finite k (bkW D l a w z q₀ L₀ (b+1)):=
  bkX hn hi
 rw[decompose hD]
 have he:= @aJe k _ _ _ _ (bls D l a w z q₀ L₀ (b+1)) (bkW D l a w z q₀ L₀ (b+1))
  blu ht (disjoint hD l a w z q₀ L₀ (b+1))
 rw[he]
 exact congrArg (finrank k (bls D l a w z q₀ L₀ (b+1)) + ·) (bkY hn l a w z q₀ L₀ b)
theorem blv(hD:0<D.natDegree)(hl:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  finrank k (bls D l a w z q₀ L₀ b)+D.natDegree*aBj l a w z q₀ L₀ b =
   D.natDegree*((l+1)*count a w z q₀ L₀):=by
 have hr:=aJt (M:=ahJ k) (stack k l a w z q₀ L₀ D.natDegree) (aHD D b)
 have hh:Function.Injective (LinearMap.mulLeft k (tangent k^b)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ (aKi k)) h
 rw[blg hD hl hs,ahM (k:=k) (M:=ahJ k) (N:=ahJ k) (blf k l a w z q₀ L₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,blj] at hr
 change finrank k (bls D l a w z q₀ L₀ b)+finrank k (blf k l a w z q₀ L₀ D.natDegree b)=_ at hr
 rw[mul_left_comm D.natDegree,←hr]
 apply congrArg (Nat.add _)
 rw[aBj,blf]
 by_cases hh:b≤a
 · rw[ite_eq_left hh,ite_eq_left hh,blj];ring
 rw[ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]
theorem blb(hD:0<D.natDegree)(hb:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  finrank k (bjw D l a w z q₀ L₀ b)+D.natDegree*(∑j∈range b,aBj l a w z q₀ L₀ (j+1))=
   D.natDegree*(b*((l+1)*count a w z q₀ L₀)):=by
 induction b with
 | zero=>rw[bkN,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
 | succ b ih=>
  rw[blc hD,sum_range_succ,mul_add,add_comm (D.natDegree*_),add_add_add_comm,
   blv hD hb hs,ih (by omega)]
  ring
end aaa.adH
end
end
end BevelDepth
section BevelExact
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def degree(a w z p L₀:ℕ):= ∑x∈tiles a w z p L₀,x.degree
def depth(a w z p L₀:ℕ):= ∑x∈tiles a w z p L₀,(x 1+x 2+x 3)
def bjx(a w z p L₀:ℕ):= ∑x∈tiles a w z p L₀,(x 0+1).choose 2
def bk6(v:ℕ)(x:Shape):Shape:=vec (x 0+v) (x 1) (x 2) (x 3)
def bkS(v:ℕ)(x:Shape):Shape:=vec (x 0-v) (x 1) (x 2) (x 3)
theorem asC(v:ℕ)(x:Shape):bkS v (bk6 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.add_sub_cancel _ _
 all_goals rfl
theorem shrink(h:v≤x 0):bk6 v (bkS v x)=x:=by
 ext i;fin_cases i
 · exact Nat.sub_add_cancel h
 all_goals rfl
theorem bkL(x:Shape)(v a w z p L₀:ℕ):
  bk6 v x∈tiles (a+v) w z p (L₀+v)↔x∈tiles a w z p L₀:=by
 rw[afH,afH,ad8,adW,ad8 x,adW x]
 change (x 0+v+x 1+x 2+x 3≤a+v∧x 1+2*x 2+3*x 3≤w∧x 3≤z∧x 2+x 3≤p ∧
  x 0+v+x 1+x 2+x 3+(x 1+x 2+x 3)≤L₀+v)↔_
 omega
theorem bkP(hj:j<l)(hs:a≤L₀)(w z p:ℕ):
  aBj l a w z p L₀ (j+1)= ∑x∈tiles a w z p L₀,if j<x 0 then (l-j) else 0:=by
 rw[←sum_filter,sum_const,smul_eq_mul,mul_comm,aBj]
 split
 · rename_i he
   rw[show l-(j+1)+1=l-j by omega,count]
   apply congrArg ((l-j)*·)
   refine card_nbij' (bk6 (j+1)) (bkS (j+1)) ?_ ?_ ?_ ?_
   · intro x hx
     have h:=(bkL x (j+1) _ _ _ _ _).mpr hx
     rw[Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)] at h
     exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
   · intro x hx
     obtain⟨h,hx'⟩:=mem_filter.mp hx
     change bkS (j+1) x∈tiles (a-(j+1)) w z p (L₀-(j+1))
     rw[←bkL _ (j+1),shrink (by omega:j+1≤x 0),Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)]
     exact h
   · exact fun x _=>asC _ _
   · exact fun _ hx=>shrink (mem_filter.mp hx).2
 · rename_i he
   have hg:(tiles a w z p L₀).filter (fun x=>j<x 0)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain⟨hx,hy⟩:=mem_filter.mp hx
    have hz:=(afH.mp hx).1
    rw[adW] at hz;omega
   rw[hg,card_empty,mul_zero]
theorem bk5(hv:v≤l):
  (∑j∈range v,(l-j))+(v+1).choose 2=(l+1)*v:=by
 induction v with
 | zero=>simp
 | succ v ih=>
  specialize ih (by omega)
  rw[sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
  omega
theorem blw(ha:a≤b)(hb:b≤l)(hs:a≤L₀)(w z p:ℕ):
  (∑j∈range b,aBj l a w z p L₀ (j+1))+bjx a w z p L₀+(l+1)*depth a w z p L₀ =
  (l+1)*degree a w z p L₀:=by
 have hh:(∑j∈range b,aBj l a w z p L₀ (j+1)) =
   ∑x∈tiles a w z p L₀,∑j∈range b,if j<x 0 then l-j else 0:=by
  rw[sum_comm (s:=tiles a w z p L₀)]
  exact sum_congr rfl fun j hj=>bkP ((mem_range.mp hj).trans_le hb) hs w z p
 rw[hh,bjx,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have hd:=(afH.mp hx).1
 rw[adW] at hd
 have hf:(range b).filter (fun j=>j<x 0)=range (x 0):=by
  ext j
  rw[mem_filter,mem_range,mem_range];omega
 rw[←sum_filter,hf,bk5 (by omega),adW,←Nat.mul_add]
 ring
theorem bjf(hD:0<D.natDegree)(ha:a≤b)(hb:b≤l)(hs:a≤L₀)(w z p:ℕ):
  finrank k (bjw D l a w z p L₀ b)+D.natDegree*((l+1)*degree a w z p L₀)=
  D.natDegree*((l+1)*(b*count a w z p L₀+depth a w z p L₀)+bjx a w z p L₀):=by
 rw[←blw ha hb hs,mul_add,mul_add,←add_assoc,←add_assoc,blb hD hb hs]
 ring
end aaa.adH
end
end
end BevelExact
end
section
noncomputable section
namespace aaa.aag
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
def bmO(H:ahI k)(α β:k)(a w z q₀ m:ℕ):Submodule k (Image α m):=
 (cell k a w z q₀).map ((aFD α β m).comp (LinearMap.mulLeft k H))
def bmI(H:ahI k)(α β:k)(a w z q₀ m:ℕ):=
 (bmO H α β a w z q₀ m).mkQ.comp (aFD α β m)
theorem bmQ(hb:H∈cell k b u 2 r₀)(ha:b≤a)(hw:u≤w)(hz:2≤z)(hr:r₀≤q₀):
  bmO H α β (a-b) (w-u) (z-2) (q₀-r₀) m≤area α β a w z q₀ m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=product hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr] at hg
theorem bmK:bmI H α β a w z q₀ m F=0↔
  ∃G∈cell k a w z q₀,aGg α^m∣aHn α β (F-H*G):=by
 rw[bmI,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←aHM,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←aHM,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩
theorem bmP(hp:ajj α β H j)(a w z q₀ m:ℕ):
  finrank k (bmO H α β a w z q₀ m)=finrank k (area α β a w z q₀ (m-j)):=by
 apply aIX
 intro F
 change aFD α β m (H*F)=0↔aFD α β (m-j) F=0
 rw[aHM,aHM,hp.cancel]
theorem bmJ[CharP k 2130706433](hb:H∈cell k b u 2 r₀)(ha:b≤a)
  (hw:u≤w)(hz:2≤z)(hr:r₀≤q₀)(hp:ajj α β H j)(hB:biy (a-b) (w-u) (z-2) (q₀-r₀) n)(hm:m-j≤n)
  (P:Submodule k (ahI k))(hP:P≤cell k a w z q₀):
  finrank k (P.map (bmI H α β (a-b) (w-u) (z-2) (q₀-r₀) m))+aas (a-b) (w-u) (z-2) (q₀-r₀) (m-j)
   ≤ aas a w z q₀ m:=by
 let f:=aFD α β m
 let V:=bmO H α β (a-b) (w-u) (z-2) (q₀-r₀) m
 have hl:V≤(cell k a w z q₀).map f:=bmQ hb ha hw hz hr
 have h₁:Module.Finite k ((cell k a w z q₀).map f):=bmF
 have hg:=aHY _ f _ hl
 rw[show finrank k V=aas (a-b) (w-u) (z-2) (q₀-r₀) (m-j) from
  (bmP hp _ _ _ _ m).trans (hB.rank hm α β)] at hg
 have h₂:Module.Finite k ((cell k a w z q₀).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (bmE ..)
end aaa.aag
end
end
section
section DoubleReserve
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
def atj(k:Type)[Field k](a w l q₀ d n:ℕ):=
 aG5 k (bgQ.ayn a w l q₀) (fun x=>n-d*x.degree)
instance bmR:Module.Finite k (atj k a w l q₀ d n):=aHg
theorem bln(k:Type)[Field k](a w l q₀ d n:ℕ):
  finrank k (atj k a w l q₀ d n)=bgQ.space a w l q₀ d n:=aG6 ..
theorem blq:F∈atj k a w l q₀ d n↔
  ∀x∈F.support,x∈bgQ.ayn a w l q₀∧(F.coeff x).natDegree+d*x.degree<n:=by
 rw[atj,aG7]
 exact forall_congr' fun x=>forall_congr' fun _=>and_congr_right' (by omega)
theorem bgv:atj k a w l q₀ d n≤cell k a w l q₀:=
 fun _ hF=>bk3.mpr fun x hx=>(blq.mp hF x hx).1
theorem bmS(hn:0<n):
  F∈atj k a w z q₀ d n↔F∈cell k a w z q₀∧altitude d F<n:=by
 constructor
 · intro h
   refine⟨bgv h,?_⟩
   have he:altitude d F≤n-1:=by
    refine aFw.mpr fun x hx=> ?_
    have:=(blq.mp h x hx).2
    omega
   omega
 rintro ⟨h₁,h₂⟩
 exact blq.mpr fun x hx=>⟨bk3.mp h₁ x hx,(af6 d F x hx).trans_lt h₂⟩
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure bim(b u a w z q₀ r₀ m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:2≤z
 joint:r₀≤q₀
 high:∃n,m≤n∧biy (a-b) (w-u) (z-2) (q₀-r₀) n
 aKP:∀j≤b+u,
  aas a w z q₀ (m-e*j)≤δ+aas (a-b) (w-u) (z-2) (q₀-r₀) (m-(e+1)*j)
variable{δ:ℕ}
theorem bim.fee[CharP k 2130706433](h:bim H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
  (hh:H∈cell k H.totalDegree (Raw.index H) 2 r₀)(hH:Atom R H)(hp:ajj α β H j)(d n:ℕ):
  finrank k ((atj k a w z q₀ d n).map
   (bmI H α β (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 have hh:=bmJ (H:=H) hh
  h.size h.width h.cap h.joint hp hb (show m-e*j-j≤t by omega)
  (atj k a w z q₀ d n) bgv
 have hl:=h.aKP j (aHV hH hp.divides)
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)
section
def bmL(pin msg:ι→k)(μ:ι→ℕ)(H:ahI k)(a w z q₀ d n:ℕ):Submodule k (ahI k) where
 carrier:={F | F∈atj k a w z q₀ d n∧aKr pin msg μ H F}
 zero_mem':=⟨zero_mem _,fun _=>⟨0,by rw[mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
 add_mem':=by
  rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
  refine⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
  obtain⟨F',hf⟩:=h₁ i
  obtain⟨G',hg⟩:=h₂ i
  use F'+G'
  rw[mul_add,add_sub_add_comm,map_add]
  exact dvd_add hf hg
 smul_mem':=by
  rintro c F ⟨hF,hh⟩
  refine⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
  obtain⟨G,hg⟩:=hh i
  use c•G
  rw[mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hg _
theorem bmH:F∈bmL pin msg μ H a w z q₀ d n↔
  F∈atj k a w z q₀ d n∧aKr pin msg μ H F:=Iff.rfl
theorem bmN:bmL pin msg μ H a w z q₀ d n≤atj k a w z q₀ d n:=
 fun _ hf=>hf.1
instance bmG:Module.Finite k (bmL pin msg μ H a w z q₀ d n):=
 Submodule.finiteDimensional_of_le bmN
variable[Fintype ι]
theorem bmM[CharP k 2130706433](h:bim H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
  (hh:H∈cell k H.totalDegree (Raw.index H) 2 r₀)(hH:Raw.Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  bgQ.space a w z q₀ d n≤262144*δ+finrank k (bmL pin msg (fun i=>m-e*μ i) H a w z q₀ d n):=by
 let f (i:ι):=bmI H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ bmO H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=atj k a w z q₀ d n)
  (W:=bmL pin msg (fun i=>m-e*μ i) H a w z q₀ d n) (P:=T) f (by
   intro F hF hh
   refine bmH.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=bmK.mp (hh i)
   exact⟨G,hg⟩)
 rw[bln] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>h.fee hh hH (hp i) d n
end
end aaa.aag
end
end
end DoubleReserve
section DoublePile
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def count(a w z q₀:ℕ):=(bgQ.ayn a w z q₀).card
def bgs(k:Type)[Field k](l a w z q₀:ℕ):=aab.ahN l (cell k a w z q₀)
def stack(k:Type)[Field k](l a w z q₀ h:ℕ):=aab.ahN l (atj k a w z q₀ 0 h)
theorem bk1:P∈bgs k l a w z q₀↔P.natDegree≤l∧ ∀i,P.coeff i∈cell k a w z q₀:=
 ag5
theorem bk2:P∈stack k l a w z q₀ h↔P.natDegree≤l∧ ∀i,P.coeff i∈atj k a w z q₀ 0 h:=
 ag5
theorem blm:stack k l a w z q₀ h≤bgs k l a w z q₀:=afg le_rfl bgv
theorem blp:atj k a w z q₀ d n≤awu k a w w d n:=fun _ hf=>bld hf
theorem bll:stack k l a w z q₀ h≤aBV k l a w h:=afg le_rfl blp
theorem bgt:bgs k l a w z q₀≤ahS k l a w:=
 afg le_rfl (fun _ hf=>(bgm.bio.mp (bio.mp hf).1).1)
instance bkZ:Module.Finite k (stack k l a w z q₀ h):=
 Submodule.finiteDimensional_of_le bll
theorem blj(k:Type)[Field k](l a w z q₀ h:ℕ):
  finrank k (stack k l a w z q₀ h)=(l+1)*(h*count a w z q₀):=by
 rw[stack,ahO,bln,bgQ.space]
 simp[count,smul_eq_mul,mul_comm]
theorem bkO(ha:a≤b):cell k a w z q₀≤cell k b w z q₀:=by
 intro F hF
 exact bio.mpr ⟨aFB ha le_rfl le_rfl (bio.mp hF).1,(bio.mp hF).2⟩
theorem bli(hF:F∈cell k b u r r₀)(hP:P∈bgs k l a w z q₀):
  LC F*P∈bgs k l (b+a) (u+w) (r+z) (r₀+q₀):=by
 obtain⟨hd,h⟩:=bk1.mp hP
 refine bk1.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact product hF (h i)
theorem blh(D:Polynomial k)(hP:P∈bgs k l a w z q₀):
  LC (cc D)*P∈bgs k l a w z q₀:=by
 have hc:cc D∈cell k 0 0 0 0:=bio.mpr ⟨aFK D,abo.const _⟩
 simpa only[zero_add] using bli hc hP
theorem thin(hh:0<h):
  F∈atj k a w z q₀ 0 h↔F∈cell k a w z q₀∧ ∀x,(F.coeff x).natDegree<h:=by
 constructor
 · intro hF
   refine⟨bgv hF,fun x=> ?_⟩
   by_cases hx:x∈F.support
   · simpa only[zero_mul,add_zero] using (blq.mp hF _ hx).2
   rw[MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
   exact hh
 rintro ⟨hF,hg⟩
 exact blq.mpr fun x hx=>⟨bk3.mp hF x hx,by simpa using hg x⟩
theorem bk4(f:Polynomial k→ Polynomial k)(hf:f 0=0)
  (hF:F∈cell k a w z q₀):aIU f F∈cell k a w z q₀:=by
 refine bk3.mpr fun x hx=>bk3.mp hF x ?_
 by_contra he
 exact mem_support_iff.mp hx (by rw[aIW f hf,notMem_support_iff.mp he,hf])
theorem bkQ(hD:0<D.natDegree)(hF:F∈cell k a w z q₀):
  ∃G∈atj k a w z q₀ 0 D.natDegree,∃R∈cell k a w z q₀,F=G+cc D*R:=by
 have hd:(0:Polynomial k)%D=0:=by simp
 have hq:(0:Polynomial k)/D=0:=by simp
 refine⟨aIU (· % D) F,(thin hD).mpr ⟨bk4 _ hd hF,fun x=> ?_⟩,
  aIU (· / D) F,bk4 _ hq hF,?_⟩
 · rw[aIW _ hd]
   exact Polynomial.natDegree_mod_lt _ hD.ne'
 ext x:1
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,aIW _ hd,aIW _ hq]
 exact(EuclideanDomain.mod_add_div _ _).symm
theorem bkR(hD:0<D.natDegree)(hP:P∈bgs k l a w z q₀):
  ∃Q∈stack k l a w z q₀ D.natDegree,∃S∈bgs k l a w z q₀,P=Q+LC (cc D)*S:=by
 obtain⟨hd,h⟩:=bk1.mp hP
 have hp (i:Fin (l+1)):=bkQ hD (h i.val)
 choose G hG R hR he using hp
 let v (i:Fin (l+1)):atj k a w z q₀ 0 D.natDegree:=⟨G i,hG i⟩
 let rows₀ (i:Fin (l+1)):cell k a w z q₀:=⟨R i,hR i⟩
 refine⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_add,Polynomial.coeff_C_mul]
 rcases lt_or_ge i (l+1) with hi|hi
 · rw[aHR v hi,aHR rows₀ hi]
   exact he ⟨i,hi⟩
 rw[aHQ v hi,aHQ rows₀ hi,mul_zero,add_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
end aaa.aag
end
end
end DoublePile
section DoubleTangent
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem bk0:xx 0∈cell k 1 0 0 0:=by
 refine bk3.mpr fun x hx=> ?_
 rw[MvPolynomial.support_X,mem_singleton] at hx
 subst x
 rw[bgQ.inside,ad8,adW]
 simp[Finsupp.single_apply]
theorem bk7(hh:0<h)(hF:F∈atj k a w z q₀ 0 h):
  xx 0*F∈atj k (a+1) w z q₀ 0 h:=by
 obtain⟨hb,hf⟩:=(thin hh).mp hF
 refine(thin hh).mpr ⟨?_,?_⟩
 · simpa only[zero_add,add_comm 1] using product bk0 hb
 rw[mul_comm]
 exact Light.aJz hh hf _
theorem bkT(hh:0<h)(hF:xx 0*F∈atj k a w z q₀ 0 h):
  F∈atj k (a-1) w z q₀ 0 h∧(a=0→F=0):=by
 have ht:=aab.aJm hh (blp hF)
 refine⟨blq.mpr fun x hx=> ?_,ht.2⟩
 have hz:Finsupp.single (0:Coord) 1+x∈(xx 0*F).support:=by
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
  exact MvPolynomial.mem_support_iff.mp hx
 have he:=(blq.mp hF _ hz).1
 rw[bgQ.inside] at he
 have hx':=(aGx.mp ht.1 x hx)
 have hy:=entry.mp hx'.1
 simp only[Finsupp.add_apply,Finsupp.single_apply] at he
 norm_num at he
 exact⟨bgQ.inside.mpr ⟨hy.1,hy.2.1,by omega,by omega⟩,hx'.2⟩
theorem blr(ha:a≤b):atj k a w z q₀ 0 h≤atj k b w z q₀ 0 h:=by
 intro F hF
 refine blq.mpr fun x hx=>⟨?_,(blq.mp hF x hx).2⟩
 exact bk3.mp (bkO ha (bgv hF)) x hx
theorem bk9(hh:0<h)(hP:P∈stack k l a w z q₀ h):
  tangent k*P∈stack k (l+1) (a+1) w z q₀ h:=by
 obtain⟨hd,hc⟩:=bk2.mp hP
 refine bk2.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[aKh]
   omega
 rw[aKg]
 refine Submodule.sub_mem _ ?_ (bk7 hh (hc i))
 cases i with
 | zero=>rw[Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
 | succ i=>rw[Polynomial.coeff_X_mul];exact blr (by omega) (hc i)
theorem bkU(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ h)(i:ℕ):
  P.coeff i∈atj k (a-1) w z q₀ 0 h∧(a=0→ P.coeff i=0):=by
 induction i with
 | zero=>
  apply bkT hh
  have he:=(bk2.mp hP).2 0
  rw[aKg,Polynomial.coeff_X_mul_zero,zero_sub] at he
  exact(Submodule.neg_mem_iff _).mp he
 | succ i ih=>
  apply bkT hh
  have he:=(bk2.mp hP).2 (i+1)
  rw[aKg,Polynomial.coeff_X_mul] at he
  exact(Submodule.sub_mem_iff_right _ (blr (Nat.sub_le _ _) ih.1)).mp he
theorem drop_one(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ h):
  P∈stack k (l-1) (a-1) w z q₀ h∧(a=0→ P=0):=by
 refine⟨bk2.mpr ⟨?_,fun i=>(bkU hh hP i).1⟩,fun ha=> ?_⟩
 · by_cases he:P=0
   · rw[he,Polynomial.natDegree_zero];omega
   have hd:=(bk2.mp hP).1
   rw[Polynomial.natDegree_mul (aKi _) he,aKh] at hd
   omega
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(bkU hh hP i).2 ha
theorem bk8(hh:0<h)(hP:P∈stack k l a w z q₀ h)(b:ℕ):
  tangent k^b*P∈stack k (l+b) (a+b) w z q₀ h:=by
 induction b with
 | zero=>simpa only[pow_zero,one_mul,add_zero] using hP
 | succ b ih=>
  rw[pow_succ',mul_assoc]
  exact bk9 hh ih
theorem bkV(hh:0<h)(hP:tangent k^b*P∈stack k l a w z q₀ h):
  P∈stack k (l-b) (a-b) w z q₀ h∧(a<b→ P=0):=by
 induction b generalizing l a with
 | zero=>
  rw[pow_zero,one_mul] at hP
  exact⟨hP,by omega⟩
 | succ b ih=>
  rw[pow_succ',mul_assoc] at hP
  obtain⟨hq,he⟩:=drop_one hh hP
  obtain⟨hs,hz⟩:=ih hq
  rw[Nat.sub_sub,Nat.sub_sub,add_comm 1] at hs
  refine⟨hs,fun ha=> ?_⟩
  by_cases h₀:a=0
  · exact(mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (aKi k))
  exact hz (by omega)
def blf(k:Type)[Field k](l a w z q₀ h b:ℕ):=
 if b≤a then stack k (l-b) (a-b) w z q₀ h else ⊥
theorem blg(hD:0<D.natDegree)(hl:b≤l)(a w z q₀:ℕ):
  stack k l a w z q₀ D.natDegree⊓aHD D b =
   (blf k l a w z q₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k^b)):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hp,he⟩:=Submodule.mem_inf.mp hP
   obtain⟨Q,rfl⟩:=(aJ4 hD (bll hp)).mp he
   refine⟨Q,?_,rfl⟩
   obtain⟨hq,hz⟩:=bkV hD hp
   rw[blf]
   split
   · exact hq
   change Q=0
   exact hz (by omega)
 rintro _ ⟨P,hP,rfl⟩
 change tangent k^b*P∈_
 refine Submodule.mem_inf.mpr ⟨?_,aJb D b P⟩
 rw[blf] at hP
 split at hP
 · rename_i ha
   have hh:=bk8 hD hP b
   rwa[Nat.sub_add_cancel hl,Nat.sub_add_cancel ha] at hh
 change P=0 at hP
 rw[hP,mul_zero]
 exact Submodule.zero_mem _
end aaa.aag
end
end
end DoubleTangent
section DoubleDepth
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def bjw(D:Polynomial k)(l a w z q₀ b:ℕ):=
 (bgs k l a w z q₀).map (aKk D b)
def bls(D:Polynomial k)(l a w z q₀ b:ℕ):=
 (stack k l a w z q₀ D.natDegree).map (aKk D b)
def bkW(D:Polynomial k)(l a w z q₀ b:ℕ):=
 (bgs k l a w z q₀).map (aJu D b)
theorem decompose(hD:0<D.natDegree)(l a w z q₀ b:ℕ):
  bjw D l a w z q₀ b=bls D l a w z q₀ b⊔bkW D l a w z q₀ b:=by
 apply le_antisymm
 · rintro _ ⟨P,hP,rfl⟩
   obtain⟨Q,hQ,S,hS,rfl⟩:=bkR hD hP
   rw[map_add]
   exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
 refine sup_le (Submodule.map_mono blm) ?_
 rintro _ ⟨P,hP,rfl⟩
 exact⟨_,blh D hP,rfl⟩
theorem disjoint(hD:0<D.natDegree)(l a w z q₀ b:ℕ):
  Disjoint (bls D l a w z q₀ b) (bkW D l a w z q₀ b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
 rw[lift_apply] at he
 rw[aJR]
 apply aJV (Q:=Q) hD (bll hP)
 rw[←aJR,map_sub,he,sub_self]
instance blu:Module.Finite k (bls D l a w z q₀ b):=by
 unfold bls
 infer_instance
def aBj(l a w z q₀ b:ℕ):=
 if b≤a then (l-b+1)*count (a-b) w z q₀ else 0
theorem bkX(hn:D≠0)(ih:Module.Finite k (bjw D l a w z q₀ b)):
  Module.Finite k (bkW D l a w z q₀ (b+1)):=by
 have hs:= @aJ7 k _ (ahJ k) _ _ (bgs k l a w z q₀) (aHD D (b+1)) (aHD D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>aIE (b:=b) (P:=x) hn)
 have ht:=hp ih
 exact ht
theorem bkY(hn:D≠0)(l a w z q₀ b:ℕ):
  finrank k (bkW D l a w z q₀ (b+1))=finrank k (bjw D l a w z q₀ b):=by
 have hs:= @aJ8 k _ (ahJ k) _ _ (bgs k l a w z q₀) (aHD D (b+1)) (aHD D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>aIE (b:=b) (P:=x) hn)
 exact hp
theorem bkN(D:Polynomial k)(l a w z q₀:ℕ):bjw D l a w z q₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨P,hP,rfl⟩
 rw[Submodule.mem_bot,aJR,aIF]
 exact Submodule.mem_top
theorem bkM(hD:0<D.natDegree)(l a w z q₀ b:ℕ):
  Module.Finite k (bjw D l a w z q₀ b):=by
 induction b with
 | zero=>rw[bkN];infer_instance
 | succ b ih=>
  have hn:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
  have ht:Module.Finite k (bkW D l a w z q₀ (b+1)):=
   bkX hn ih
  rw[decompose hD]
  exact finite_sup (bls D l a w z q₀ (b+1)) (bkW D l a w z q₀ (b+1)) blu ht
theorem blc(hD:0<D.natDegree)(l a w z q₀ b:ℕ):
  finrank k (bjw D l a w z q₀ (b+1))=
   finrank k (bls D l a w z q₀ (b+1))+finrank k (bjw D l a w z q₀ b):=by
 have hn:=Polynomial.ne_zero_of_natDegree_gt hD
 have hi:=bkM hD l a w z q₀ b
 have ht:Module.Finite k (bkW D l a w z q₀ (b+1)):=
  bkX hn hi
 rw[decompose hD]
 have he:= @aJe k _ _ _ _ (bls D l a w z q₀ (b+1)) (bkW D l a w z q₀ (b+1))
  blu ht (disjoint hD l a w z q₀ (b+1))
 rw[he]
 exact congrArg (finrank k (bls D l a w z q₀ (b+1)) + ·) (bkY hn l a w z q₀ b)
theorem blv(hD:0<D.natDegree)(hl:b≤l)(a w z q₀:ℕ):
  finrank k (bls D l a w z q₀ b)+D.natDegree*aBj l a w z q₀ b =
   D.natDegree*((l+1)*count a w z q₀):=by
 have hr:=aJt (M:=ahJ k) (stack k l a w z q₀ D.natDegree) (aHD D b)
 have hh:Function.Injective (LinearMap.mulLeft k (tangent k^b)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ (aKi k)) h
 rw[blg hD hl,ahM (k:=k) (M:=ahJ k) (N:=ahJ k) (blf k l a w z q₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,blj] at hr
 change finrank k (bls D l a w z q₀ b)+finrank k (blf k l a w z q₀ D.natDegree b)=_ at hr
 rw[mul_left_comm D.natDegree,←hr]
 apply congrArg (Nat.add _)
 rw[aBj,blf]
 by_cases hh:b≤a
 · rw[ite_eq_left hh,ite_eq_left hh,blj];ring
 rw[ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]
theorem blb(hD:0<D.natDegree)(hb:b≤l)(a w z q₀:ℕ):
  finrank k (bjw D l a w z q₀ b)+D.natDegree*(∑j∈range b,aBj l a w z q₀ (j+1))=
   D.natDegree*(b*((l+1)*count a w z q₀)):=by
 induction b with
 | zero=>rw[bkN,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
 | succ b ih=>
  rw[blc hD,sum_range_succ,mul_add,add_comm (D.natDegree*_),add_add_add_comm,
   blv hD hb,ih (by omega)]
  ring
end aaa.aag
end
end
end DoubleDepth
section DoubleExact
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def degree(a w z p:ℕ):= ∑x∈bgQ.ayn a w z p,x.degree
def depth(a w z p:ℕ):= ∑x∈bgQ.ayn a w z p,(x 1+x 2+x 3)
def bjx(a w z p:ℕ):= ∑x∈bgQ.ayn a w z p,(x 0+1).choose 2
def bk6(v:ℕ)(x:Shape):Shape:=vec (x 0+v) (x 1) (x 2) (x 3)
def bkS(v:ℕ)(x:Shape):Shape:=vec (x 0-v) (x 1) (x 2) (x 3)
theorem asC(v:ℕ)(x:Shape):bkS v (bk6 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.add_sub_cancel _ _
 all_goals rfl
theorem shrink(h:v≤x 0):bk6 v (bkS v x)=x:=by
 ext i;fin_cases i
 · exact Nat.sub_add_cancel h
 all_goals rfl
theorem bkL(x:Shape)(v a w z p:ℕ):
  bk6 v x∈bgQ.ayn (a+v) w z p↔x∈bgQ.ayn a w z p:=by
 rw[bgQ.inside,bgQ.inside,ad8,adW,ad8 x,adW x]
 change (x 0+v+x 1+x 2+x 3≤a+v∧x 1+2*x 2+3*x 3≤w∧x 3≤z∧x 2+x 3≤p)↔_
 omega
theorem bkP(hj:j<l)(a w z p:ℕ):
  aBj l a w z p (j+1)= ∑x∈bgQ.ayn a w z p,if j<x 0 then (l-j) else 0:=by
 rw[←sum_filter,sum_const,smul_eq_mul,mul_comm,aBj]
 split
 · rename_i he
   rw[show l-(j+1)+1=l-j by omega,count]
   apply congrArg ((l-j)*·)
   refine card_nbij' (bk6 (j+1)) (bkS (j+1)) ?_ ?_ ?_ ?_
   · intro x hx
     have h:=(bkL x (j+1) _ _ _ _).mpr hx
     rw[Nat.sub_add_cancel he] at h
     exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
   · intro x hx
     obtain⟨h,hx'⟩:=mem_filter.mp hx
     change bkS (j+1) x∈bgQ.ayn (a-(j+1)) w z p
     rw[←bkL _ (j+1),shrink (by omega:j+1≤x 0),Nat.sub_add_cancel he]
     exact h
   · exact fun x _=>asC _ _
   · exact fun _ hx=>shrink (mem_filter.mp hx).2
 · rename_i he
   have hg:(bgQ.ayn a w z p).filter (fun x=>j<x 0)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain⟨hx,hy⟩:=mem_filter.mp hx
    have hz:=(bgQ.inside.mp hx).1
    rw[adW] at hz;omega
   rw[hg,card_empty,mul_zero]
theorem bk5(hv:v≤l):
  (∑j∈range v,(l-j))+(v+1).choose 2=(l+1)*v:=by
 induction v with
 | zero=>simp
 | succ v ih=>
  specialize ih (by omega)
  rw[sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
  omega
theorem blw(ha:a≤b)(hb:b≤l)(w z p:ℕ):
  (∑j∈range b,aBj l a w z p (j+1))+bjx a w z p+(l+1)*depth a w z p =
  (l+1)*degree a w z p:=by
 have hh:(∑j∈range b,aBj l a w z p (j+1)) =
   ∑x∈bgQ.ayn a w z p,∑j∈range b,if j<x 0 then l-j else 0:=by
  rw[sum_comm (s:=bgQ.ayn a w z p)]
  exact sum_congr rfl fun j hj=>bkP ((mem_range.mp hj).trans_le hb) a w z p
 rw[hh,bjx,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have hd:=(bgQ.inside.mp hx).1
 rw[adW] at hd
 have hf:(range b).filter (fun j=>j<x 0)=range (x 0):=by
  ext j
  rw[mem_filter,mem_range,mem_range];omega
 rw[←sum_filter,hf,bk5 (by omega),adW,←Nat.mul_add]
 ring
theorem bjf(hD:0<D.natDegree)(ha:a≤b)(hb:b≤l)(w z p:ℕ):
  finrank k (bjw D l a w z p b)+D.natDegree*((l+1)*degree a w z p)=
  D.natDegree*((l+1)*(b*count a w z p+depth a w z p)+bjx a w z p):=by
 rw[←blw ha hb,mul_add,mul_add,←add_assoc,←add_assoc,blb hD hb]
 ring
end aaa.aag
end
end
end DoubleExact
end
section
section DoubleBand
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem bja(a w z:ℕ):count a w z (w/2)=bgm.mass a w z:=by
 rw[count,bgQ.bjz,bgm.mass]
theorem bjb(a w z:ℕ):degree a w z (w/2)=bgm.fw6 a w z:=by
 rw[degree,bgQ.bjz,bgm.fw6]
theorem bjc(a w z:ℕ):depth a w z (w/2)=bgm.fw7 a w z:=by
 rw[depth,bgQ.bjz,bgm.fw7]
theorem bjd(h:bgm.ajh a w z):bjx a w z (w/2)=bgm.fxd a w z:=by
 let D₀:=(Polynomial.X:Polynomial ℚ)
 have hd:D₀.natDegree=1:=Polynomial.natDegree_X
 have hd':0<D₀.natDegree:=hd.symm ▸ Nat.zero_lt_one
 have h₀:=bjf hd' (show a≤a from le_rfl) le_rfl w z (w/2)
 have h₁:=bgm.fxW hd' h (show a≤a from le_rfl) le_rfl
 have he:cell ℚ a w z (w/2)=box ℚ a w z:=by
  rw[cell,bgQ.bjz];rfl
 have hr:bjw D₀ a a w z (w/2) a=bgm.fxz D₀ a a w z a:=by
  rw[bjw,bgs,he];rfl
 rw[hr,bjb,bjc,bja,hd] at h₀
 rw[hd] at h₁
 omega
def agg(a w z p:ℕ)(f:Shape→ℕ):= ∑x∈bgQ.ayn a w z p,f x
theorem restore(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(ha:w≤a)
  (f:Shape→ℕ):
  agg a w z (w/2) f=agg a w z p f +
   ∑i∈range (w/2-p),bgQ.band a (p+1+i) (w-2*(p+1+i)) f:=by
 have h:∀n≤w/2-p,agg a w z (p+n) f=agg a w z p f +
   ∑i∈range n,bgQ.band a (p+1+i) (w-2*(p+1+i)) f:=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   intro hn
   have hu:=bgQ.fRy (k:=z) (P:=p+1+n) (R:=w-2*(p+1+n))
    (by omega:w=_) ha (by omega) (by constructor<;>omega) f
   rw[show p+1+n-1=p+n by omega] at hu
   rw[sum_range_succ,←Nat.add_assoc (agg a w z p f),←ih (by omega),show p+n.succ=p+1+n by omega]
   exact hu
 specialize h (w/2-p) le_rfl
 rwa[Nat.add_sub_of_le (by omega:p≤w/2)] at h
def vertex(v:ℤ→ℤ)(r:ℤ):=v r-v (r-1)
theorem fRn(v:ℤ→ℤ)(f:ℕ→ℤ)(h₀:v (-1)=0)(h₁:v (-2)=0)
  (h:∀b≤n,f b=vertex v b-vertex v ((b:ℤ)-1)):
  ∑b∈range (n+1),f b=vertex v n:=by
 induction n with
 | zero=>
  rw[sum_range_one,h 0 le_rfl]
  simp[vertex,h₀,h₁]
 | succ n ih=>
  rw[sum_range_succ,ih (fun b hb=>h b (by omega)),h _ le_rfl,Nat.cast_succ,
   add_sub_cancel_right]
  ring
theorem fRz(v:ℤ→ℤ)(h₀:v (-1)=0)(n:ℕ):
  ∑d∈range (n+1),vertex v (n-d:ℕ)=v n:=by
 induction n with
 | zero=>simp[vertex,h₀]
 | succ n ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  rw[vertex,Nat.cast_succ,add_sub_cancel_right]
  ring
theorem fRo(v:ℤ→ℤ)(f:Shape→ℕ)(a p r:ℕ)(M:ℤ)
  (h₀:v (-1)=0)(h₁:v (-2)=0)
  (h:∀d b,d+b≤r →
   M*((∑i∈range (a-b-p+1),f (vec i b (p-d) d)):ℕ) =
    vertex v b-vertex v ((b:ℤ)-1)):
  M*(bgQ.band a p r f:ℤ)=v r:=by
 rw[bgQ.band,Nat.cast_sum,mul_sum,←fRz v h₀ r]
 refine sum_congr rfl fun d hd=> ?_
 rw[mem_range] at hd
 rw[Nat.cast_sum,mul_sum]
 exact fRn _ _ h₀ h₁ fun b hb=>h d b (by omega)
def adt(w p:ℕ)(g:ℤ→ℤ)(M:ℤ):=(bgQ.atEnd w p g/M).toNat
theorem fRx(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(ha:w≤a)
  (f:Shape→ℕ)(g:ℤ→ℤ)(M:ℤ)(hM:0<M)
  (h:∀P R:ℕ,w=2*P+R→p<P→M*(bgQ.band a P R f:ℤ)=g R-g ((R:ℤ)-2)):
  agg a w z p f=agg a w z (w/2) f-adt w p g M:=by
 rw[restore hp hk hw ha]
 have H:∀n≤w/2-p,M*(∑i∈range n,(bgQ.band a (p+1+i) (w-2*(p+1+i)) f:ℤ)) =
   g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2):=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   intro hn
   rw[sum_range_succ,mul_add,ih (by omega),h _ _ (by omega) (by omega),
    show((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
    show(w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
   omega
 specialize H (w/2-p) le_rfl
 rw[show p+(w/2-p)=w/2 by omega,←Nat.cast_sum] at H
 rw[adt,bgQ.atEnd,←H,Int.mul_ediv_cancel_left _ (ne_of_gt hM),Int.toNat_natCast,
  Nat.add_sub_cancel]
end aaa.aag
end
end
end DoubleBand
section DoubleSums
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem fRA(n:ℕ):
  2*((∑i∈range (n+1),i:ℕ):ℤ)=(n:ℤ)*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih]
  push_cast;ring
theorem fRB(n:ℕ):
  6*((∑i∈range (n+1),(i+1).choose 2:ℕ):ℤ)=(n:ℤ)*(n+1)*(n+2):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih,←aKd (n+1),show(6:ℤ)=3*2 by rfl,
   mul_assoc (3:ℤ) 2,fRA]
  push_cast;ring
def fRp(_x:Shape):ℕ:=1
def fRq(x:Shape):=x.degree
def fRr(x:Shape):=x 1+x 2+x 3
def fRs(x:Shape):=(x 0+1).choose 2
theorem fRt(b d p n:ℕ)(hd:d≤p):
  ((∑i∈range (n+1),fRp (vec i b (p-d) d):ℕ):ℤ)=(n:ℤ)+1:=by
 simp[fRp]
theorem fRu(b d p n:ℕ)(hd:d≤p):
  2*((∑i∈range (n+1),fRq (vec i b (p-d) d):ℕ):ℤ) =
   ((n:ℤ)+1)*(n+2*(b+p)):=by
 have he (i:ℕ):fRq (vec i b (p-d) d)=i+(b+p):=by
  rw[fRq,adW]
  change i+b+(p-d)+d=i+(b+p)
  omega
 simp only[he,sum_add_distrib,sum_const,card_range,smul_eq_mul]
 rw[Nat.cast_add,mul_add,fRA]
 push_cast;ring
theorem fRv(b d p n:ℕ)(hd:d≤p):
  ((∑i∈range (n+1),fRr (vec i b (p-d) d):ℕ):ℤ)=((n:ℤ)+1)*(b+p):=by
 have he (i:ℕ):fRr (vec i b (p-d) d)=b+p:=by
  change b+(p-d)+d=b+p
  omega
 simp only[he,sum_const,card_range,smul_eq_mul]
 push_cast;rfl
theorem fRw(b d p n:ℕ)(hd:d≤p):
  6*((∑i∈range (n+1),fRs (vec i b (p-d) d):ℕ):ℤ)=(n:ℤ)*(n+1)*(n+2):=
 fRB n
end aaa.aag
end
end
end DoubleSums
end
section
noncomputable section
namespace aaa.aag
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def fRK(a p r:ℤ):=
 let q:=a-p
 16*(r+1)*(r+2)*(3*q-r+3)
def fRI(a w r:ℤ):=
 let q:=2*a-w+2
 (r+2)*(r+4)*(4*q*r+6*q+r^2+2*r)
theorem fRL(ha:2*p+r≤a)(hr:r≤p):
  96*(bgQ.band a p r fRp:ℤ)=fRK a p r:=by
 refine fRo (fRK a p) _ _ _ _ _ ?_ ?_ ?_
 · simp[fRK]<;>ring
 · simp[fRK]<;>ring
 intro d b hd
 rw[fRt _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
  Nat.cast_sub (by omega:b≤a),vertex,vertex]
 unfold fRK
 ring
theorem fRJ(ha:2*p+r≤a)(hr:r≤p):
  96*(bgQ.band a p r fRp:ℤ) =
   fRI a (2*p+r:ℕ) r-fRI a (2*p+r:ℕ) ((r:ℤ)-2):=by
 rw[fRL ha hr]
 push_cast
 unfold fRK fRI
 ring
def bjh(a w z p:ℕ):=
 bgm.bju a w z-adt w p (fRI a w) 96
theorem bji(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(hf:bgm.ajh a w z):
  count a w z p=bjh a w z p:=by
 have he (p:ℕ):count a w z p=agg a w z p fRp:=by
  simp[agg,fRp,count]
 rw[he,fRx hp hk hw hf.aTs fRp (fRI a w) 96 (by decide) ?_,
  ←he,(bja a w z),hf.bju]
 · rfl
 · intro P R hu hc
   rw[hu]
   have:=hf.aTs
   exact fRJ (by omega) (by omega)
end aaa.aag
end
end
section
noncomputable section
namespace aaa.aag
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def fRO(a p r:ℤ):=
 let q:=a-p
 80*(r+1)*(r+2)*(12*p*q-4*p*r+12*p+6*q^2+6*q-r^2+r)
def fRM(a w r:ℤ):=
 let q:=2*a-w+2
 (r+2)*(r+4)*(20*q^2*r+30*q^2+40*q*r*w-40*q*r+60*q*w-60*q-4*r^3+10*r^2*w-31*r^2+20*r*w-42*r)
theorem fRP(ha:2*p+r≤a)(hr:r≤p):
  1920*(bgQ.band a p r fRq:ℤ)=fRO a p r:=by
 refine fRo (fRO a p) _ _ _ _ _ ?_ ?_ ?_
 · simp[fRO]<;>ring
 · simp[fRO]<;>ring
 intro d b hd
 rw[show(1920:ℤ)=960*2 by rfl,mul_assoc,fRu _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
  Nat.cast_sub (by omega:b≤a),vertex,vertex]
 unfold fRO
 ring
theorem fRN(ha:2*p+r≤a)(hr:r≤p):
  1920*(bgQ.band a p r fRq:ℤ) =
   fRM a (2*p+r:ℕ) r-fRM a (2*p+r:ℕ) ((r:ℤ)-2):=by
 rw[fRP ha hr]
 push_cast
 unfold fRO fRM
 ring
def bjj(a w z p:ℕ):=
 bgm.bjs a w z-adt w p (fRM a w) 1920
theorem bjk(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(hf:bgm.ajh a w z):
  degree a w z p=bjj a w z p:=by
 have he (p:ℕ):degree a w z p=agg a w z p fRq:=by
  rfl
 rw[he,fRx hp hk hw hf.aTs fRq (fRM a w) 1920 (by decide) ?_,
  ←he,(bjb a w z),hf.bjs]
 · rfl
 · intro P R hu hc
   rw[hu]
   have:=hf.aTs
   exact fRN (by omega) (by omega)
end aaa.aag
end
end
section
noncomputable section
namespace aaa.aag
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def fRS(a p r:ℤ):=
 let q:=a-p
 80*(r+1)*(r+2)*(6*p*q-2*p*r+6*p+2*q*r-r^2+r)
def fRQ(a w r:ℤ):=
 let q:=2*a-w+2
 (-(r+2)*(r+4)*(5*q*r^2-20*q*r*w+10*q*r-30*q*w+4*r^3-5*r^2*w+21*r^2-10*r*w+22*r))
theorem fRT(ha:2*p+r≤a)(hr:r≤p):
  960*(bgQ.band a p r fRr:ℤ)=fRS a p r:=by
 refine fRo (fRS a p) _ _ _ _ _ ?_ ?_ ?_
 · simp[fRS]<;>ring
 · simp[fRS]<;>ring
 intro d b hd
 rw[fRv _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
  Nat.cast_sub (by omega:b≤a),vertex,vertex]
 unfold fRS
 ring
theorem fRR(ha:2*p+r≤a)(hr:r≤p):
  960*(bgQ.band a p r fRr:ℤ) =
   fRQ a (2*p+r:ℕ) r-fRQ a (2*p+r:ℕ) ((r:ℤ)-2):=by
 rw[fRT ha hr]
 push_cast
 unfold fRS fRQ
 ring
def bjl(a w z p:ℕ):=
 bgm.bjv a w z-adt w p (fRQ a w) 960
theorem bjm(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(hf:bgm.ajh a w z):
  depth a w z p=bjl a w z p:=by
 have he (p:ℕ):depth a w z p=agg a w z p fRr:=by
  rfl
 rw[he,fRx hp hk hw hf.aTs fRr (fRQ a w) 960 (by decide) ?_,
  ←he,(bjc a w z),hf.bjv]
 · rfl
 · intro P R hu hc
   rw[hu]
   have:=hf.aTs
   exact fRR (by omega) (by omega)
end aaa.aag
end
end
section
noncomputable section
namespace aaa.aag
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def fRW(a p r:ℤ):=
 let q:=a-p
 96*(r+1)*(r+2)*(10*q^3-10*q^2*r+30*q^2+5*q*r^2-15*q*r+20*q-r^3+3*r^2-2*r)
def fRU(a w r:ℤ):=
 let q:=2*a-w+2
 (r+2)*(r+4)*(20*q^3*r+30*q^3+15*q^2*r^2+30*q^2*r+12*q*r^3+63*q*r^2-14*q*r-120*q+2*r^4+12*r^3-8*r^2-48*r)
theorem fRX(ha:2*p+r≤a)(hr:r≤p):
  11520*(bgQ.band a p r fRs:ℤ)=fRW a p r:=by
 refine fRo (fRW a p) _ _ _ _ _ ?_ ?_ ?_
 · simp[fRW]<;>ring
 · simp[fRW]<;>ring
 intro d b hd
 rw[show(11520:ℤ)=1920*6 by rfl,mul_assoc,fRw _ _ _ _ (by omega),Nat.cast_sub (by omega:p≤a-b),
  Nat.cast_sub (by omega:b≤a),vertex,vertex]
 unfold fRW
 ring
theorem fRV(ha:2*p+r≤a)(hr:r≤p):
  11520*(bgQ.band a p r fRs:ℤ) =
   fRU a (2*p+r:ℕ) r-fRU a (2*p+r:ℕ) ((r:ℤ)-2):=by
 rw[fRX ha hr]
 push_cast
 unfold fRW fRU
 ring
def bjn(a w z p:ℕ):=
 bgm.bjg a w z-adt w p (fRU a w) 11520
theorem bjo(hp:2*p≤w)(hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4))(hw:w≤2*p+z)(hf:bgm.ajh a w z):
  bjx a w z p=bjn a w z p:=by
 have he (p:ℕ):bjx a w z p=agg a w z p fRs:=by
  rfl
 rw[he,fRx hp hk hw hf.aTs fRs (fRU a w) 11520 (by decide) ?_,
  ←he,(bjd hf),hf.bjg]
 · rfl
 · intro P R hu hc
   rw[hu]
   have:=hf.aTs
   exact fRV (by omega) (by omega)
end aaa.aag
end
end
section
section BevelMoment
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- The four weights used for the coefficient budget, clearing a factor of six. -/
def item(c d h e n g:ℕ):=c+d*n+h*g+e*(n-g+1).choose 2
theorem bkz(n:ℕ):2*(((n+1).choose 2:ℕ):ℤ)=(n:ℤ)*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.choose_succ_succ (n+1) 1,Nat.choose_one_right,Nat.cast_add,mul_add,ih]
  push_cast;ring
def bkp(a c d h e g x M:ℤ):=
 6*c+3*d*(2*a+1-M)+6*h*g+e*(3*x^2+6*x+2-3*(x+1)*M+M^2)
theorem bkt{g:ℕ}(ha:g+n≤a)(c d h e:ℕ):
  6*((∑i∈range n,item c d h e (a-i) g:ℕ):ℤ) =
   (n:ℤ)*bkp a c d h e g ((a:ℤ)-g) n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih (by omega)]
  have he:=bkz (a-n-g)
  rw[Nat.cast_sub (by omega:g≤a-n),Nat.cast_sub (by omega:n≤a)] at he
  rw[item,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
   Nat.cast_sub (by omega:n≤a)]
  rw[Nat.cast_succ]
  unfold bkp
  linear_combination (3*(e:ℤ))*he
def bkF(d h e x M:ℤ):=6*d-12*h+e*(18*x+18-10*M)
theorem bkD(a c d h e g x M i:ℤ):
  bkp a c d h e (g-2*i) (x+2*i) (M-2*i) =
  bkp a c d h e g x M+bkF d h e x M*i+28*e*i^2:=by
 unfold bkp bkF
 ring
def bkB(r M A B C n:ℤ):=
 bkA ((r+1)*M) ((r+2)*M-2*(r+1)) (M-2*(r+2)) A B C n -
  2*(15*n^2*(n-1)^2*A+2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*B+
   5*n^2*(n-1)^2*(2*n^2-2*n-1)*C)
theorem bkC(r M A B C:ℤ)(n:ℕ):
  60*(∑i∈range n,((i:ℤ)+1)*(i+1+r)*(M-2*i)*(A+B*i+C*(i:ℤ)^2)) =
   bkB r M A B C n:=by
 induction n with
 | zero=>simp[bkB,bkA]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  push_cast
  unfold bkB bkA
  ring
end aaa.adH
end
end
end BevelMoment
section BevelTotals
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.x₀ (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
def bkr(a w Y₀ c d h e r:ℕ):=
 let M:ℤ:=(Y₀:ℤ)-r
 let G:ℤ:=(w:ℤ)-r
 let x₀:ℤ:=(a:ℤ)-G
 bkB r M (bkp a c d h e G x₀ M)
  (bkF d h e x₀ M) (28*e) (↑((Y₀+1-r)/2))
def bkq(a w Y₀ c d h e j:ℕ):=
 bjU j * ∑i∈range (Y₀-j),item c d h e (a-i) (w-j)
theorem bkw(ha:3*w≤2*a)(hw:2*Y₀≤w)(hr:r≤1)(c d h e:ℕ):
  360*((∑k∈range ((Y₀+1-r)/2),bkq a w Y₀ c d h e (2*k+r):ℕ):ℤ) =
   bkr a w Y₀ c d h e r:=by
 unfold bkr
 dsimp only
 rw[←bkC,Nat.cast_sum,show(360:ℤ)=60*6 by rfl,mul_assoc,Finset.mul_sum]
 congr 1
 refine sum_congr rfl fun j hj=> ?_
 rw[mem_range] at hj
 have he:2*j+r<Y₀:=by omega
 have hn:w-(2*j+r)+(Y₀-(2*j+r))≤a:=by omega
 rw[bkq,Nat.cast_mul,mul_left_comm,bkt hn,bjU,
  show(2*j+r)/2=j by omega,show(2*j+r+1)/2=j+r by omega,
  Nat.cast_sub (le_of_lt he),Nat.cast_sub (by omega:2*j+r≤w)]
 push_cast
 rw[show(Y₀:ℤ)-(2*j+r)=(Y₀:ℤ)-r-2*j by ring,
   show(w:ℤ)-(2*j+r)=(w:ℤ)-r-2*j by ring,
   show(a:ℤ)-(w-r-2*(j:ℤ))=(a:ℤ)-(w-r)+2*j by ring,
   bkD]
 ring
def bkG(a w Y₀ c d h e:ℕ):=
 (bkr a w Y₀ c d h e 0+bkr a w Y₀ c d h e 1).toNat/360
theorem bkH(ha:3*w≤2*a)(hw:2*Y₀≤w)(c d h e:ℕ):
  bkG a w Y₀ c d h e=bjA a w Y₀ (item c d h e):=by
 rw[bkG,←bkw ha hw (by decide:0≤1),←bkw ha hw (by decide:1≤1),
  Nat.sub_zero,Nat.add_sub_cancel]
 change _= ∑j∈range Y₀,bkq a w Y₀ c d h e j
 rw[bkK (bkq a w Y₀ c d h e) Y₀]
 simp only[add_zero]
 omega
/-- The weight of a row contributes only its first three binomial moments. -/
def μOne(r M n:ℤ):=bkB r M 3 0 0 n
def μTwo(r M n:ℤ):=bkB r M (3*(M-1)) (-6) 0 n
def μThree(r M n:ℤ):=bkB r M ((M-1)*(M-2)) (6-4*M) 4 n
theorem bkE(r M n A B C:ℤ):
  bkB r M (3*A+3*(M-1)*B+(M-1)*(M-2)*C) (-6*B+(6-4*M)*C) (4*C) n =
  A*μOne r M n+B*μTwo r M n+C*μThree r M n:=by
 unfold μOne μTwo μThree bkB bkA
 ring
def bku(a w Y₀ c d h e:ℤ):=
 2*(c+d*a+h*(w+1-Y₀))+e*(a+Y₀-w)*(a+Y₀-w-1)
def bkv(a w Y₀ d h e:ℤ):=2*h+4*e-d-3*e*(a+Y₀-w)
theorem bkI(r Y₀ n a w c d h e:ℤ):
  bkB r (Y₀-r) (bkp a c d h e (w-r) (a-(w-r)) (Y₀-r))
   (bkF d h e (a-(w-r)) (Y₀-r)) (28*e) n =
   bku a w Y₀ c d h e*μOne r (Y₀-r) n +
   bkv a w Y₀ d h e*μTwo r (Y₀-r) n+(7*e)*μThree r (Y₀-r) n:=by
 rw[←bkE]
 unfold bkp bkF bku bkv
 congr 1<;>ring
theorem bks(n:ℤ):
  μOne 0 (2*n) n+μOne 1 (2*n-1) n=60*n*(n+1)^2*(n+2) ∧
  μTwo 0 (2*n) n+μTwo 1 (2*n-1) n=12*n*(n+1)*(n+2)*(4*n^2+3*n-2) ∧
  μThree 0 (2*n) n+μThree 1 (2*n-1) n=2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3):=by
 unfold μOne μTwo μThree bkB bkA
 refine⟨?_,?_,?_⟩<;>ring
theorem bkx(n:ℤ):
  μOne 0 (2*n+1) (n+1)+μOne 1 (2*n) n=30*(n+1)*(n+2)*(2*n^2+6*n+3) ∧
  μTwo 0 (2*n+1) (n+1)+μTwo 1 (2*n) n=12*n*(n+1)*(n+2)*(4*n^2+13*n+8) ∧
  μThree 0 (2*n+1) (n+1)+μThree 1 (2*n) n=2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9):=by
 unfold μOne μTwo μThree bkB bkA
 refine⟨?_,?_,?_⟩<;>ring
def bkn(y:ℕ):ℕ×ℕ×ℕ:=
 let n:=y/2
 if y%2=0 then
  (60*n*(n+1)^2*(n+2),12*n*(n+1)*(n+2)*(4*n^2+3*n-2),
   2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3))
 else
  (30*(n+1)*(n+2)*(2*n^2+6*n+3),12*n*(n+1)*(n+2)*(4*n^2+13*n+8),
   2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9))
theorem bko(y:ℕ):
  μOne 0 y ((↑((y+1)/2:ℕ)))+μOne 1 ((y:ℤ)-1) (↑(y/2))= ↑(bkn y).1 ∧
  μTwo 0 y ((↑((y+1)/2:ℕ)))+μTwo 1 ((y:ℤ)-1) (↑(y/2))= ↑(bkn y).2.1 ∧
  μThree 0 y ((↑((y+1)/2:ℕ)))+μThree 1 ((y:ℤ)-1) (↑(y/2))= ↑(bkn y).2.2:=by
 unfold bkn
 generalize hn:y/2=n
 by_cases he:y%2=0
 · rw[if_pos he,show(y+1)/2=n by omega,show(y:ℤ)=2*(n:ℤ) by omega]
   obtain⟨h₁,h₂,h₃⟩:=bks n
   rw[h₁,h₂,h₃]
   cases n with
   | zero=>norm_num
   | succ n=>
    simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
     Nat.cast_sub (show 1≤n+1 by omega),
     Nat.cast_sub (show 2≤4*(n+1)^2+3*(n+1) by omega),
     Nat.cast_sub (show 3≤8*(n+1)^2+8*(n+1) by omega)]
    push_cast
    simp
 · rw[if_neg he,show(y+1)/2=n+1 by omega,show(y:ℤ)=2*(n:ℤ)+1 by omega,
    Int.add_sub_cancel,Nat.cast_add,Nat.cast_one]
   obtain⟨h₁,h₂,h₃⟩:=bkx n
   rw[h₁,h₂,h₃]
   cases n with
   | zero=>norm_num
   | succ n=>
    simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
     Nat.cast_sub (show 9≤8*(n+1)^2+16*(n+1) by omega)]
    push_cast
    simp
def bjp(a w y c d h e:ℕ):=
 if y=0 then 0 else
 let x:=a+y-w
 let(u,v,t):=bkn y
 ((2*(c+d*a+h*(w+1))+e*x*x)*u+(2*h+4*e)*v+7*e*t -
  ((2*h*y+e*x)*u+(d+3*e*x)*v))/360
theorem bkJ(a w y c d h e:ℕ):
  bkr a w y c d h e 0+bkr a w y c d h e 1 =
  bku a w y c d h e * ↑(bkn y).1 +
  bkv a w y d h e * ↑(bkn y).2.1+(7*(e:ℤ))*↑(bkn y).2.2:=by
 obtain⟨h₁,h₂,h₃⟩:=bko y
 unfold bkr
 dsimp only
 rw[bkI,bkI,←h₁,←h₂,←h₃]
 rw[Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_zero,Nat.cast_one,sub_zero]
 ring
theorem bky{a w:ℕ}(ha:w≤a)(y c d h e:ℕ):
  bjp a w y c d h e=bkG a w y c d h e:=by
 unfold bjp bkG
 rw[bkJ]
 split
 · subst y
   norm_num[bkn]
 · dsimp only
   have sub (x y:ℕ):x-y=((x:ℤ)-y).toNat:=by omega
   rw[sub]
   congr 2
   unfold bku bkv
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show w≤a+y by omega)]
   push_cast
   ring
theorem bjq(ha:3*w≤2*a)(hw:2*Y₀≤w)(c d h e:ℕ):
  bjp a w Y₀ c d h e=bjA a w Y₀ (item c d h e):=by
 rw[bky (by omega:w≤a),bkH ha hw]
end aaa.adH
end
end
end BevelTotals
end
section
noncomputable section
namespace aaa.adH
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def aml(a w z p m:ℕ):= ∑x∈bgQ.ayn a w z p,bgQ.charge w z p m x
theorem bjL(hp:w≤2*p+1)(a z:ℕ):bgQ.ayn a w z p=adI.entries a w z:=by
 ext x
 rw[bgQ.inside,entry,ad8]
 omega
theorem biS(hp:w≤2*p+1)(a z m:ℕ):aml a w z p m=cost a w z m:=by
 rw[aml,bjL hp,cost]
 refine sum_congr rfl fun x hx=> ?_
 have hw:=(entry.mp hx).2.1
 rw[ad8] at hw
 unfold bgQ.charge asd.bg6.fee asd.bg6.auT adI.ajE asd.fee asd.auT
 rw[bgQ.saturation (by omega:w-(x 1+2*x 2+3*x 3)+x 1≤2*(p-(x 2+x 3))+1)]
theorem bjK(hz:w≤z)(a:ℕ):adI.entries a w z=adI.entries a w w:=by
 ext x
 rw[entry,entry,ad8]
 omega
theorem bjV(hz:w≤z)(hw:b+2*c+3*d≤w)(a:ℕ):
  asd.auT w z a b c d=asd.auT w w a b c d:=by
 apply le_antisymm
 · rw[asd.unbounded hw,asd.auT]
   apply Nat.add_le_add_left
   exact le_min (le_trans (min_le_left ..) (min_le_left ..))
    (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..) (le_trans (min_le_left ..) (min_le_left ..))))
     (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..)
      (le_trans (min_le_right ..) (min_le_left ..))))
      (le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_left ..)))))
 · unfold asd.auT asd.aaK asd.limit
   gcongr
theorem biI(hp:w≤2*p+1)(hz:w≤z)(a m:ℕ):
  aml a w z p m=cost a w w m:=by
 rw[biS hp,cost,bjK hz,cost]
 refine sum_congr rfl fun x hx=> ?_
 have hw:=(entry.mp hx).2.1
 rw[ad8] at hw
 unfold adI.ajE asd.fee
 rw[bjV hz hw]
theorem biD(hp:w≤2*p+1)(h:bgm.biy a w z n):
  aag.biy a w z p n:=by
 refine⟨h.1,?_⟩
 change aml a w z p n≤_
 rw[biS hp,bgQ.space,bjL hp]
 exact h.2
theorem biH(hp:w≤2*p+1)(hz:w≤z)(h:Balanced a w n):
  aag.biy a w z p n:=by
 refine⟨h.1,?_⟩
 change aml a w z p n≤_
 rw[biI hp hz,bgQ.space,bjL hp,bjK hz]
 exact h.2
end aaa.adH
end
end
section
section BevelLedger
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Biv aab
variable{Y₀:ℕ}
theorem bje(hp:w≤2*p+1)(hz:w≤z)(a:ℕ):
  bgQ.ayn a w z p=adI.entries a w w:=by
 rw[bjL hp,bjK hz]
theorem bjy(ha:w≤a)(hp:w≤2*p+1)(hz:w≤z):
  aag.bjx a w z p=aGP a w:=by
 let D₀:=(Polynomial.X:Polynomial ℚ)
 have hd:D₀.natDegree=1:=Polynomial.natDegree_X
 have hd':0<D₀.natDegree:=hd.symm ▸ Nat.zero_lt_one
 have h₀:=aag.bjf hd' (show a≤a from le_rfl) le_rfl w z p
 have h₁:=aab.aEI hd' ha (show a≤a from le_rfl) le_rfl
 have he:aag.cell ℚ a w z p=box ℚ a w w:=by
  rw[aag.cell,bje hp hz];rfl
 have hr:aag.bjw D₀ a a w z p a=aab.aJO D₀ a a w a:=by
  rw[aag.bjw,aag.bgs,he];rfl
 rw[hr,aag.degree,aag.depth,aag.count,bje hp hz,hd] at h₀
 rw[aFP,aFV,aHc,hd] at h₁
 omega
inductive Model(a w z p:ℕ):Prop
 | plain (ha:w≤a) (hp:w≤2*p+1) (hz:w≤z)
 | cropped (hp:w≤2*p+1) (hf:bgm.ajh a w z)
 | both (hp:2*p≤w) (hk:(3*z≤w∧z+2≤p∧2*w≤5*p+4)) (hw:w≤2*p+z) (hf:bgm.ajh a w z)
def bi2(a w z p:ℕ):=
 if w≤2*p+1 then
  if w≤z then aiJ a w else bgm.bju a w z
 else aag.bjh a w z p
theorem bi3(h:Model a w z p):bi2 a w z p=aag.count a w z p:=by
 unfold bi2
 cases h with
 | plain ha hp hz=>
  rw[if_pos hp,if_pos hz]
  rw[aag.count,bje hp hz,←aGo ha];rfl
 | cropped hp hf=>
  have:=hf.deep
  rw[if_pos hp,if_neg (by omega:¬w≤z),←hf.bju,←aag.bja,
   aag.count,aag.count,bgQ.bjz,bjL hp]
 | both hp hk hw hf=>
  by_cases he:w≤2*p+1
  · have:p=w/2:=by omega
    subst p
    have:=hf.deep
    rw[if_pos he,if_neg (by omega:¬w≤z),aag.bja,hf.bju]
  rw[if_neg he,aag.bji hp hk hw hf]
def bi4(a w z p:ℕ):=
 if w≤2*p+1 then
  if w≤z then aFQ a w else bgm.bjs a w z
 else aag.bjj a w z p
theorem bi5(h:Model a w z p):bi4 a w z p=aag.degree a w z p:=by
 unfold bi4
 cases h with
 | plain ha hp hz=>
  rw[if_pos hp,if_pos hz]
  rw[aag.degree,bje hp hz,←aFR ha];rfl
 | cropped hp hf=>
  have:=hf.deep
  rw[if_pos hp,if_neg (by omega:¬w≤z),←hf.bjs,←aag.bjb,
   aag.degree,aag.degree,bgQ.bjz,bjL hp]
 | both hp hk hw hf=>
  by_cases he:w≤2*p+1
  · have:p=w/2:=by omega
    subst p
    have:=hf.deep
    rw[if_pos he,if_neg (by omega:¬w≤z),aag.bjb,hf.bjs]
  rw[if_neg he,aag.bjk hp hk hw hf]
def bi6(a w z p:ℕ):=
 if w≤2*p+1 then
  if w≤z then aFW a w else bgm.bjv a w z
 else aag.bjl a w z p
theorem bi7(h:Model a w z p):bi6 a w z p=aag.depth a w z p:=by
 unfold bi6
 cases h with
 | plain ha hp hz=>
  rw[if_pos hp,if_pos hz]
  rw[aag.depth,bje hp hz,←aFX ha];rfl
 | cropped hp hf=>
  have:=hf.deep
  rw[if_pos hp,if_neg (by omega:¬w≤z),←hf.bjv,←aag.bjc,
   aag.depth,aag.depth,bgQ.bjz,bjL hp]
 | both hp hk hw hf=>
  by_cases he:w≤2*p+1
  · have:p=w/2:=by omega
    subst p
    have:=hf.deep
    rw[if_pos he,if_neg (by omega:¬w≤z),aag.bjc,hf.bjv]
  rw[if_neg he,aag.bjm hp hk hw hf]
def bi8(a w z p:ℕ):=
 if w≤2*p+1 then
  if w≤z then aGQ a w else bgm.bjg a w z
 else aag.bjn a w z p
theorem bi9(h:Model a w z p):bi8 a w z p=aag.bjx a w z p:=by
 unfold bi8
 cases h with
 | plain ha hp hz=>
  rw[if_pos hp,if_pos hz]
  rw[bjy ha hp hz,aGR ha]
 | cropped hp hf=>
  have:=hf.deep
  rw[if_pos hp,if_neg (by omega:¬w≤z),←hf.bjg,←aag.bjd hf,
   aag.bjx,aag.bjx,bgQ.bjz,bjL hp]
 | both hp hk hw hf=>
  by_cases he:w≤2*p+1
  · have:p=w/2:=by omega
    subst p
    have:=hf.deep
    rw[if_pos he,if_neg (by omega:¬w≤z),aag.bjd hf,hf.bjg]
  rw[if_neg he,aag.bjo hp hk hw hf]
end aaa.adH
end
end
end BevelLedger
section BevelActual
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
theorem bjB(a w z p L:ℕ):
  tiles a w z p L=tiles a w z p (a+w-(a+w-L)):=by
 ext x
 rw[afH,afH,ad8]
 omega
theorem bjr(x:Shape):x.degree-(x 1+x 2+x 3)=x 0:=by
 rw[adW]
 omega
def bjC(a w z p L:ℕ):=
 bi2 a w z p-bjp a w (a+w-L) 1 0 0 0
theorem bjD(hf:Fit a w z p (a+w-L))(hm:Model a w z p):
  bjC a w z p L=count a w z p L:=by
 have he:=bjt hf (item 1 0 0 0)
 simp only[item,zero_mul,zero_add,one_mul,add_zero,bjr,sum_const,smul_eq_mul,mul_one] at he
 rw[bjC,bi3 hm,bjq hf.aTs hf.narrow,aag.count,count,bjB a w z p L]
 conv at he=>
  rhs
  arg 2
  change bjA a w (a+w-L) (item 1 0 0 0)
 omega
def bjE(a w z p L:ℕ):=
 bi4 a w z p-bjp a w (a+w-L) 0 1 0 0
theorem bjF(hf:Fit a w z p (a+w-L))(hm:Model a w z p):
  bjE a w z p L=degree a w z p L:=by
 have he:=bjt hf (item 0 1 0 0)
 simp only[item,zero_mul,zero_add,one_mul,add_zero,bjr,sum_const,smul_eq_mul,mul_one] at he
 rw[bjE,bi5 hm,bjq hf.aTs hf.narrow,aag.degree,degree,bjB a w z p L]
 conv at he=>
  rhs
  arg 2
  change bjA a w (a+w-L) (item 0 1 0 0)
 omega
def bjG(a w z p L:ℕ):=
 bi6 a w z p-bjp a w (a+w-L) 0 0 1 0
theorem bjH(hf:Fit a w z p (a+w-L))(hm:Model a w z p):
  bjG a w z p L=depth a w z p L:=by
 have he:=bjt hf (item 0 0 1 0)
 simp only[item,zero_mul,zero_add,one_mul,add_zero,bjr,sum_const,smul_eq_mul,mul_one] at he
 rw[bjG,bi7 hm,bjq hf.aTs hf.narrow,aag.depth,depth,bjB a w z p L]
 conv at he=>
  rhs
  arg 2
  change bjA a w (a+w-L) (item 0 0 1 0)
 omega
def bjI(a w z p L:ℕ):=
 bi8 a w z p-bjp a w (a+w-L) 0 0 0 1
theorem bjJ(hf:Fit a w z p (a+w-L))(hm:Model a w z p):
  bjI a w z p L=bjx a w z p L:=by
 have he:=bjt hf (item 0 0 0 1)
 simp only[item,zero_mul,zero_add,one_mul,add_zero,bjr,sum_const,smul_eq_mul,mul_one] at he
 rw[bjI,bi9 hm,bjq hf.aTs hf.narrow,aag.bjx,bjx,bjB a w z p L]
 conv at he=>
  rhs
  arg 2
  change bjA a w (a+w-L) (item 0 0 0 1)
 omega
end aaa.adH
end
end
end BevelActual
end
section
section BevelStore
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem bno(hF:F∈frame k a w z q₀ L₀):LC F∈bgs k 0 a w z q₀ L₀:=by
 refine bk1.mpr ⟨by simp,fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_C_zero];exact hF
 | succ i=>rw[Polynomial.coeff_C_succ];exact zero_mem _
theorem bnr(hP:P∈bgs k l a w z q₀ L₀):P*LV∈bgs k (l+1) a w z q₀ L₀:=by
 obtain⟨hd,hf⟩:=bk1.mp hP
 refine bk1.mpr ⟨(Polynomial.natDegree_mul_le).trans
  (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_mul_X_zero];exact zero_mem _
 | succ i=>rw[Polynomial.coeff_mul_X];exact hf i
theorem bnp(hP:P∈bgs k l a w z q₀ L₀)(A B:Polynomial k):
  P*line A B∈bgs k (l+1) a w z q₀ L₀:=by
 have h₁:=blh A (bnr hP)
 have h₂:=blh B hP
 rw[aab.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
 have h₃:bgs k l a w z q₀ L₀≤bgs k (l+1) a w z q₀ L₀:=afg (Nat.le_succ l) le_rfl
 exact Submodule.add_mem _ h₁ (h₃ h₂)
theorem bnq(hP:P∈bgs k l a w z q₀ L₀)(A B:Polynomial k)(i:ℕ):
  P*line A B^i∈bgs k (l+i) a w z q₀ L₀:=by
 induction i with
 | zero=>rwa[pow_zero,mul_one,add_zero]
 | succ i ih=>
  rw[pow_succ,←mul_assoc,←Nat.add_assoc]
  exact bnp ih A B
theorem bnn(hP:P∈bgs k l a w z q₀ L₀)(A B C D:Polynomial k):
  polar l (line A B) (line C D) P∈bgs k l a w z q₀ L₀:=by
 obtain⟨hd,hf⟩:=bk1.mp hP
 rw[aGN hd]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hx:=bnq (bnq (bno (hf i)) A B i) C D (l-i)
 rwa[zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx
theorem bic(A:ajz k)(P:ahJ k)(hp:P∈bgs k l a w z q₀ L₀):
  A.swap l P∈bgs k l a w z q₀ L₀:=
 bnn hp _ _ _ _
theorem bnm(a w z q₀ L₀ d n:ℕ):
  n*count a w z q₀ L₀≤volume a w z q₀ L₀ d n+d*degree a w z q₀ L₀:=by
 rw[count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>by omega
theorem bnl(hn:d*a≤n)(w z q₀ L₀:ℕ):
  n*count a w z q₀ L₀=volume a w z q₀ L₀ d n+d*degree a w z q₀ L₀:=by
 rw[count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun x hx=>
  (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (afH.mp hx).1).trans hn)).symm
theorem bnw(hh:H∈frame k c u t₀ r₀ L₁)(hc:c≤a)(hu:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hL:L₁≤L₀)
  (hP:P∈bgs k l (a-c) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)):LC H*P∈bgs k l a w z q₀ L₀:=by
 have hx:=bli hh hP
 rwa[Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hL] at hx
def bnt(pin msg:ι→k)(μ:ι→ℕ)(H:ahI k)(D:Polynomial k)
  (π:ahJ k →ₗ[k] ahJ k)(l a w z q₀ L₀ t₀ r₀ L₁ d n:ℕ):=
 aKs (k:=k) (M:=ahJ k) (aHD D a)
  (bgs k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
  (aab.ahN l (bmL pin msg μ H a w z q₀ L₀ d n)) (LinearMap.mulLeft k (LC H)) π
theorem bnk:P∈bnt pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n↔
  P∈aab.ahN l (bmL pin msg μ H a w z q₀ L₀ d n) ∧
   ∃S∈bgs k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁),π P-LC H*S∈aHD D a:=by
 unfold bnt
 exact aKE (M:=ahJ k) (aHD D a)
  (bgs k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
  (aab.ahN l (bmL pin msg μ H a w z q₀ L₀ d n))
  (LinearMap.mulLeft k (LC H)) π P
theorem bgw:bnt pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n≤aab.ahN l (atj k a w z q₀ L₀ d n):=
 fun _ hp=>afg le_rfl bmN (bnk.mp hp).1
theorem bgx:bnt pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n≤aKo pin msg μ H D π l a w d n:=by
 intro P hp
 obtain⟨hP,S,hS,he⟩:=bnk.mp hp
 refine aKC.mpr ⟨afg le_rfl ?_ hP,S,bgt hS,he⟩
 intro F hF
 exact⟨blp hF.1,hF.2⟩
instance bnu:Module.Finite k (bnt pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=ahJ k) bgx
theorem bnv(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hL:L₁≤L₀)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (bmL pin msg μ H a w z q₀ L₀ d n)+
    finrank k (bjw D l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) a) ≤
   finrank k (bjw D l a w z q₀ L₀ a)+finrank k (bnt pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n):=by
 have hs:= @aKt k _ (ahJ k) _ _ (bgs k l a w z q₀ L₀) (aHD D a)
  (bgs k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁))
  (aab.ahN l (bmL pin msg μ H a w z q₀ L₀ d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (bkM hD l a w z q₀ L₀ a) (ahP (l:=l) (V:=bmL pin msg μ H a w z q₀ L₀ d n))
 have h₃:=h₂ (fun P hP=>hp P (afg le_rfl (bmN.trans bgv) hP))
 have h₄:=h₃ (fun P hP=>bnw ht ha hw hz hr hL hP)
 have h₅:=h₄ (fun P=>aJQ (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
 rw[←ahO]
 exact h₅
end aaa.adH
end
end
end BevelStore
section BevelCash
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def bip(l a w z q₀ L₀ t₀ r₀ L₁ b u n L h:ℕ):=
 (l+1)*(n*count a w z q₀ L₀+L*count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
  h*depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*bjx (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)
def biq(l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c:ℕ):=
 (l+1)*(n*count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*degree a w z q₀ L₀+h*depth a w z q₀ L₀+262144*δ+c)+h*bjx a w z q₀ L₀
theorem bns{L:ℕ}(hn:L+131071*(a-b)≤n)(w z q₀ L₀ h:ℕ):
  (n+h*a)*count (a-b) w z q₀ L₀ =
   volume (a-b) w z q₀ L₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀ L₀+L*count (a-b) w z q₀ L₀:=by
 have he:(131071+h)*(a-b)≤n+h*a-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h (Nat.sub_le a b)
  omega
 rw[←bnl he,←add_mul,Nat.sub_add_cancel (by omega)]
variable[Fintype ι][CharP k 2130706433]
theorem bgo(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:bim H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:biq l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   bip l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (bnt pin msg (fun i=>m-e*μ i) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=bnm a w z q₀ L₀ (131071+h) (n+h*a)
 have h₂:=bns hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
 have h₃:=bjf hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=bjf hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
 have h₅:=bmM hM ht hh hf hc (131071+h) (n+h*a)
 have h₆:=bnv hh hD hM.size hM.width hM.cap hM.joint hM.aOt ht hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact aaa.aab.aKV (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (bjx a w z q₀ L₀) (bjx (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end aaa.adH
end
end
end BevelCash
end
section
noncomputable section
namespace aaa.adH
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def aeA{B:Type} [CommSemiring B](F:MvPolynomial Coord B):=
 weightedTotalDegree aag.tag F
theorem pair_mul(hf:F≠0)(hg:G≠0):aeA (F*G)=aeA F+aeA G:=by
 let L:=FractionRing (Polynomial k)
 let φ:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
 have he (T:ahI k):aeA (φ T)=aeA T:=by
  unfold aeA weightedTotalDegree φ
  rw[ahK]
 rw[←he,map_mul,aeA,aia _ (ajp hf) (ajp hg)]
 exact congrArg₂ Nat.add (he F) (he G)
def aTw{B:Type} [CommSemiring B](F:MvPolynomial Coord B):=
 weightedTotalDegree slope F
theorem bm0(hf:F≠0)(hg:G≠0):aTw (F*G)=aTw F+aTw G:=by
 let L:=FractionRing (Polynomial k)
 let φ:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
 have he (T:ahI k):aTw (φ T)=aTw T:=by
  unfold aTw weightedTotalDegree φ
  rw[ahK]
 rw[←he,map_mul,aTw,aia _ (ajp hf) (ajp hg)]
 exact congrArg₂ Nat.add (he F) (he G)
theorem bgr:F∈frame k a w z q₀ L₀↔
  F.totalDegree≤a∧Raw.index F≤w∧bgm.bgp F≤z∧aeA F≤q₀∧aTw F≤L₀:=by
 rw[bio,aag.bio,bgm.bmT,aeA,aTw]
 simp only[weightedTotalDegree,Finset.sup_le_iff,abo]
 tauto
theorem bh5(H:ahI k):
  bgm.bgp H≤Raw.index H∧aeA H≤Raw.index H:=by
 constructor
 · refine Finset.sup_le fun x hx=> ?_
   rw[bgm.aem]
   have he:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
   rw[ad8] at he
   omega
 · refine Finset.sup_le fun x hx=> ?_
   rw[aag.aem]
   have he:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
   rw[ad8] at he
   omega
theorem aTr(H:ahI k):H.totalDegree≤aTw H ∧
  aTw H≤H.totalDegree+Raw.index H:=by
 constructor
 · refine Finset.sup_le fun x hx=> ?_
   have he:Finsupp.weight slope x≤aTw H:=Finset.le_sup (f:=fun x:Shape=>Finsupp.weight slope x) hx
   rw[aei] at he
   change x.degree≤aTw H
   omega
 · refine Finset.sup_le fun x hx=> ?_
   rw[aei]
   have he:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
   have ht:x.degree≤H.totalDegree:=le_totalDegree hx
   rw[ad8] at he
   omega
def bmX(H:ahI k)(a w z q₀ L₀ t₀ r₀ L₁ d n:ℕ):=
 (atj k (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)
instance bmZ:Module.Finite k (bmX H a w z q₀ L₀ t₀ r₀ L₁ d n):=by
 unfold bmX
 infer_instance
theorem bmY(H:ahI k)(a w z q₀ L₀ t₀ r₀ L₁ d n:ℕ):
  finrank k (bmX H a w z q₀ L₀ t₀ r₀ L₁ d n) ≤
   volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-altitude d H):=by
 rw[←bln k]
 exact Submodule.finrank_map_le ..
theorem bmV(ht:bgm.bgp H=t₀∨w-Raw.index H≤z-t₀)(hp:aeA H=r₀∨w-Raw.index H≤q₀-r₀)(hsl:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hF:F∈atj k a w z q₀ L₀ d n)(hd:H∣F):
  F∈bmX H a w z q₀ L₀ t₀ r₀ L₁ d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (blq.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(bmS hn).mp hF
 rw[bgr,totalDegree_mul_of_isDomain h₁ h₂,aGc h₁ h₂,
  bgm.bmU,degreeOf_mul_eq h₁ h₂,←bgm.bmU H,←bgm.bmU G,pair_mul h₁ h₂,bm0 h₁ h₂] at hb
 rw[aFy h₁ h₂] at hh
 have⟨hv,hq⟩:=bh5 G
 have hs:=(aTr G).2
 refine⟨G,(bmS (by omega)).mpr ⟨bgr.mpr ⟨by omega,by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩
variable{V:Submodule k (ahJ k)}
theorem bmW(htop:bgm.bgp H=t₀∨w-Raw.index H≤z-t₀)(hp₀:aeA H=r₀∨w-Raw.index H≤q₀-r₀)(hsl:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hv:V≤aab.ahN l (atj k a w z q₀ L₀ d n))
  (hh:∀P∈aab.axa V H l a w d n r,LC H∣P):
  finrank k (aab.axa V H l a w d n r)≤(l+1)*volume (a-H.totalDegree)
   (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H):=by
 have he:aab.axa V H l a w d n r≤aab.ahN l (bmX H a w z q₀ L₀ t₀ r₀ L₁ d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=ag5.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact ag5.mpr ⟨hd,fun i=>bmV htop hp₀ hsl (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=ahJ k) he).trans ?_
 rw[ahO]
 exact Nat.mul_le_mul_left _ (bmY ..)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{ρ:ahJ k→M}
 {V:Submodule k (ahJ k)}{aav:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{ajC bdr:ℕ→ℕ}
theorem bgu[Module.Finite k V](hz:faithful H E ρ)(htop:bgm.bgp H=t₀∨w-Raw.index H≤z-t₀)(hp₀:aeA H=r₀∨w-Raw.index H≤q₀-r₀)(hsl:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hv:V≤aab.ahN l (atj k a w z q₀ L₀ d n))
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*ajC t)
  (hV:∀P∈V,ρ P∈cap (w+1))
  (hg: ∑t∈range (w+1),ajC t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
   (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈aKz E ρ (aab.axa V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (aKz E ρ (aab.axa V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈aab.axa V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>aLq hz (hx w le_rfl _ (aKv hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*ajC t) bdr r≤(l+1)*c:=by
  apply(aKu ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have hv':V≤aGB k l a w d n:=hv.trans (afg le_rfl blp)
 have hb:=aKJ (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
  (aav:=due w (fun t=>(l+1)*ajC t) bdr) (m:=bdr w) hz
  (fun r _=>aKB h₀ hc hf hm hV hr r)
 rw[aKN hv'] at hb
 exact hp.not_ge (hb.trans (Nat.add_le_add hh (bmW htop hp₀ hsl hv hs)))
end aaa.adH
end
end
section
section DoubleStore
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem bno(hF:F∈cell k a w z q₀):LC F∈bgs k 0 a w z q₀:=by
 refine bk1.mpr ⟨by simp,fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_C_zero];exact hF
 | succ i=>rw[Polynomial.coeff_C_succ];exact zero_mem _
theorem bnr(hP:P∈bgs k l a w z q₀):P*LV∈bgs k (l+1) a w z q₀:=by
 obtain⟨hd,hf⟩:=bk1.mp hP
 refine bk1.mpr ⟨(Polynomial.natDegree_mul_le).trans
  (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_mul_X_zero];exact zero_mem _
 | succ i=>rw[Polynomial.coeff_mul_X];exact hf i
theorem bnp(hP:P∈bgs k l a w z q₀)(A B:Polynomial k):
  P*line A B∈bgs k (l+1) a w z q₀:=by
 have h₁:=blh A (bnr hP)
 have h₂:=blh B hP
 rw[aab.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
 have h₃:bgs k l a w z q₀≤bgs k (l+1) a w z q₀:=afg (Nat.le_succ l) le_rfl
 exact Submodule.add_mem _ h₁ (h₃ h₂)
theorem bnq(hP:P∈bgs k l a w z q₀)(A B:Polynomial k)(i:ℕ):
  P*line A B^i∈bgs k (l+i) a w z q₀:=by
 induction i with
 | zero=>rwa[pow_zero,mul_one,add_zero]
 | succ i ih=>
  rw[pow_succ,←mul_assoc,←Nat.add_assoc]
  exact bnp ih A B
theorem bnn(hP:P∈bgs k l a w z q₀)(A B C D:Polynomial k):
  polar l (line A B) (line C D) P∈bgs k l a w z q₀:=by
 obtain⟨hd,hf⟩:=bk1.mp hP
 rw[aGN hd]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hx:=bnq (bnq (bno (hf i)) A B i) C D (l-i)
 rwa[zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx
theorem bic(A:ajz k)(P:ahJ k)(hp:P∈bgs k l a w z q₀):
  A.swap l P∈bgs k l a w z q₀:=
 bnn hp _ _ _ _
theorem bnm(a w z q₀ d n:ℕ):
  n*count a w z q₀≤bgQ.space a w z q₀ d n+d*degree a w z q₀:=by
 rw[count,mul_comm,←smul_eq_mul,←sum_const,bgQ.space,degree,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>by omega
theorem bnl(hn:d*a≤n)(w z q₀:ℕ):
  n*count a w z q₀=bgQ.space a w z q₀ d n+d*degree a w z q₀:=by
 rw[count,mul_comm,←smul_eq_mul,←sum_const,bgQ.space,degree,mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun x hx=>
  (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (bgQ.inside.mp hx).1).trans hn)).symm
theorem bnw(hh:H∈cell k c u 2 r₀)(hc:c≤a)(hu:u≤w)(hz:2≤z)(hr:r₀≤q₀)
  (hP:P∈bgs k l (a-c) (w-u) (z-2) (q₀-r₀)):LC H*P∈bgs k l a w z q₀:=by
 have hx:=bli hh hP
 rwa[Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr] at hx
def bnt(pin msg:ι→k)(μ:ι→ℕ)(H:ahI k)(D:Polynomial k)
  (π:ahJ k →ₗ[k] ahJ k)(l a w z q₀ r₀ d n:ℕ):=
 aKs (k:=k) (M:=ahJ k) (aHD D a)
  (bgs k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
  (aab.ahN l (bmL pin msg μ H a w z q₀ d n)) (LinearMap.mulLeft k (LC H)) π
theorem bnk:P∈bnt pin msg μ H D π l a w z q₀ r₀ d n↔
  P∈aab.ahN l (bmL pin msg μ H a w z q₀ d n) ∧
   ∃S∈bgs k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀),π P-LC H*S∈aHD D a:=by
 unfold bnt
 exact aKE (M:=ahJ k) (aHD D a)
  (bgs k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
  (aab.ahN l (bmL pin msg μ H a w z q₀ d n))
  (LinearMap.mulLeft k (LC H)) π P
theorem bgw:bnt pin msg μ H D π l a w z q₀ r₀ d n≤aab.ahN l (atj k a w z q₀ d n):=
 fun _ hp=>afg le_rfl bmN (bnk.mp hp).1
theorem bgx:bnt pin msg μ H D π l a w z q₀ r₀ d n≤aKo pin msg μ H D π l a w d n:=by
 intro P hp
 obtain⟨hP,S,hS,he⟩:=bnk.mp hp
 refine aKC.mpr ⟨afg le_rfl ?_ hP,S,bgt hS,he⟩
 intro F hF
 exact⟨blp hF.1,hF.2⟩
instance bnu:Module.Finite k (bnt pin msg μ H D π l a w z q₀ r₀ d n):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=ahJ k) bgx
theorem bnv(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)(hz:2≤z)(hr:r₀≤q₀)
  (ht:H∈cell k H.totalDegree (Raw.index H) 2 r₀)
  (hp:∀P∈bgs k l a w z q₀,π P∈bgs k l a w z q₀)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (bmL pin msg μ H a w z q₀ d n)+
    finrank k (bjw D l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) a) ≤
   finrank k (bjw D l a w z q₀ a)+finrank k (bnt pin msg μ H D π l a w z q₀ r₀ d n):=by
 have hs:= @aKt k _ (ahJ k) _ _ (bgs k l a w z q₀) (aHD D a)
  (bgs k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
  (aab.ahN l (bmL pin msg μ H a w z q₀ d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (bkM hD l a w z q₀ a) (ahP (l:=l) (V:=bmL pin msg μ H a w z q₀ d n))
 have h₃:=h₂ (fun P hP=>hp P (afg le_rfl (bmN.trans bgv) hP))
 have h₄:=h₃ (fun P hP=>bnw ht ha hw hz hr hP)
 have h₅:=h₄ (fun P=>aJQ (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
 rw[←ahO]
 exact h₅
end aaa.aag
end
end
end DoubleStore
section DoubleCash
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def bip(l a w z q₀ r₀ b u n L h:ℕ):=
 (l+1)*(n*count a w z q₀+L*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree (a-b) (w-u) (z-2) (q₀-r₀)+
  h*depth (a-b) (w-u) (z-2) (q₀-r₀))+h*bjx (a-b) (w-u) (z-2) (q₀-r₀)
def biq(l a w z q₀ r₀ b u n h δ c:ℕ):=
 (l+1)*(n*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree a w z q₀+h*depth a w z q₀+262144*δ+c)+h*bjx a w z q₀
theorem bns{L:ℕ}(hn:L+131071*(a-b)≤n)(w z q₀ h:ℕ):
  (n+h*a)*count (a-b) w z q₀ =
   bgQ.space (a-b) w z q₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀+L*count (a-b) w z q₀:=by
 have he:(131071+h)*(a-b)≤n+h*a-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h (Nat.sub_le a b)
  omega
 rw[←bnl he,←add_mul,Nat.sub_add_cancel (by omega)]
variable[Fintype ι][CharP k 2130706433]
theorem bgo(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)
  (ht:H∈cell k H.totalDegree (Raw.index H) 2 r₀)
  (hp:∀P∈bgs k l a w z q₀,π P∈bgs k l a w z q₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:bim H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:biq l a w z q₀ r₀ H.totalDegree (Raw.index H) n D.natDegree δ c <
   bip l a w z q₀ r₀ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*bgQ.space (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (bnt pin msg (fun i=>m-e*μ i) H D π l a w z q₀ r₀ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=bnm a w z q₀ (131071+h) (n+h*a)
 have h₂:=bns hn (w-u) (z-2) (q₀-r₀) h
 have h₃:=bjf hD (show a≤a from le_rfl) hl w z q₀
 have h₄:=bjf hD (show a-b≤a from Nat.sub_le _ _) hl (w-u) (z-2) (q₀-r₀)
 have h₅:=bmM hM ht hh hf hc (131071+h) (n+h*a)
 have h₆:=bnv hh hD hM.size hM.width hM.cap hM.joint ht hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact aaa.aab.aKV (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀) (count (a-b) (w-u) (z-2) (q₀-r₀))
  (degree a w z q₀) (degree (a-b) (w-u) (z-2) (q₀-r₀)) (depth a w z q₀) (depth (a-b) (w-u) (z-2) (q₀-r₀))
  (bjx a w z q₀) (bjx (a-b) (w-u) (z-2) (q₀-r₀)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end aaa.aag
end
end
end DoubleCash
end
section
noncomputable section
namespace aaa.aag
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def aeA{B:Type} [CommSemiring B](F:MvPolynomial Coord B):=
 weightedTotalDegree tag F
theorem pair_mul(hf:F≠0)(hg:G≠0):aeA (F*G)=aeA F+aeA G:=by
 let L:=FractionRing (Polynomial k)
 let φ:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
 have he (T:ahI k):aeA (φ T)=aeA T:=by
  unfold aeA weightedTotalDegree φ
  rw[ahK]
 rw[←he,map_mul,aeA,aia _ (ajp hf) (ajp hg)]
 exact congrArg₂ Nat.add (he F) (he G)
theorem bgr:F∈cell k a w z q₀↔
  F.totalDegree≤a∧Raw.index F≤w∧bgm.bgp F≤z∧aeA F≤q₀:=by
 rw[bio,bgm.bmT,aeA,weightedTotalDegree,Finset.sup_le_iff]
 tauto
def bmX(H:ahI k)(a w z q₀ r₀ d n:ℕ):=
 (atj k (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)
instance bmZ:Module.Finite k (bmX H a w z q₀ r₀ d n):=by
 unfold bmX
 infer_instance
theorem bmY(H:ahI k)(a w z q₀ r₀ d n:ℕ):
  finrank k (bmX H a w z q₀ r₀ d n) ≤
   bgQ.space (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d (n-altitude d H):=by
 rw[←bln k]
 exact Submodule.finrank_map_le ..
theorem bmV(ht:bgm.bgp H=2)(hp:aeA H=r₀)(hF:F∈atj k a w z q₀ d n)(hd:H∣F):
  F∈bmX H a w z q₀ r₀ d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (blq.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(bmS hn).mp hF
 rw[bgr,totalDegree_mul_of_isDomain h₁ h₂,aGc h₁ h₂,
  bgm.bmU,degreeOf_mul_eq h₁ h₂,←bgm.bmU H,←bgm.bmU G,ht,pair_mul h₁ h₂,hp] at hb
 rw[aFy h₁ h₂] at hh
 refine⟨G,(bmS (by omega)).mpr ⟨bgr.mpr ⟨by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩
variable{V:Submodule k (ahJ k)}
theorem bmW(htop:bgm.bgp H=2)(hp₀:aeA H=r₀)(hv:V≤aab.ahN l (atj k a w z q₀ d n))
  (hh:∀P∈axa V H l a w d n r,LC H∣P):
  finrank k (axa V H l a w d n r)≤(l+1)*bgQ.space (a-H.totalDegree)
   (w-Raw.index H) (z-2) (q₀-r₀) d (n-Raw.altitude d H):=by
 have he:axa V H l a w d n r≤aab.ahN l (bmX H a w z q₀ r₀ d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=ag5.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact ag5.mpr ⟨hd,fun i=>bmV htop hp₀ (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=ahJ k) he).trans ?_
 rw[ahO]
 exact Nat.mul_le_mul_left _ (bmY ..)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{ρ:ahJ k→M}
 {V:Submodule k (ahJ k)}{aav:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{ajC bdr:ℕ→ℕ}
theorem bgu[Module.Finite k V](hz:faithful H E ρ)(htop:bgm.bgp H=2)(hp₀:aeA H=r₀)(hv:V≤aab.ahN l (atj k a w z q₀ d n))
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*ajC t)
  (hV:∀P∈V,ρ P∈cap (w+1))
  (hg: ∑t∈range (w+1),ajC t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*bgQ.space (a-H.totalDegree) (w-Raw.index H)
   (z-2) (q₀-r₀) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈aKz E ρ (axa V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (aKz E ρ (axa V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈axa V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>aLq hz (hx w le_rfl _ (aKv hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*ajC t) bdr r≤(l+1)*c:=by
  apply(aKu ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have hv':V≤aGB k l a w d n:=hv.trans (afg le_rfl blp)
 have hb:=aKJ (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
  (aav:=due w (fun t=>(l+1)*ajC t) bdr) (m:=bdr w) hz
  (fun r _=>aKB h₀ hc hf hm hV hr r)
 rw[aKN hv'] at hb
 exact hp.not_ge (hb.trans (Nat.add_le_add hh (bmW htop hp₀ hv hs)))
end aaa.aag
end
end
section
section DoubleStrip
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open aaa.aab
variable{a b c d e f g h i j l m n p q r s t u v w z q₀ r₀:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def rate(r₀:ℕ)(i:Coord):=if r₀=2 then 2*tag i else aab.scale i
def aqL(r₀:ℕ)(x:Shape):=Finsupp.weight (rate r₀) x
def afz(r₀:ℕ)(F:MvPolynomial Coord E):=weightedTotalDegree (rate r₀) F
theorem fR0(r₀:ℕ)(x:Shape):
  aqL r₀ x=2*x 2+(if r₀=2 then 2 else 3)*x 3:=by
 by_cases he:r₀=2
 · rw[aqL,Finsupp.weight_eq_sum]
   simp[Fin.sum_univ_succ,smul_eq_mul,rate,he,tag];ring
 · have hr:rate r₀=aab.scale:=by funext i;simp[rate,he]
   simpa only[aqL,hr,he,ite_false,aab.tail] using aab.aen x
def fwf(a w z q₀ r₀ r:ℕ):=(bgQ.ayn a w z q₀).filter (fun x=>aqL r₀ x<r)
def fwg(E:Type)[Field E](a w z q₀ r₀ r:ℕ):=
 restrictSupport E (↑(fwf a w z q₀ r₀ r):Set Shape)
theorem afB:x∈fwf a w z q₀ r₀ r↔x.degree≤a∧ord x≤w∧x 3≤z∧x 2+x 3≤q₀∧aqL r₀ x<r:=by
 rw[fwf,mem_filter,bgQ.inside,ad8]
 omega
theorem afD:F∈fwg E a w z q₀ r₀ r↔ ∀x∈F.support,x∈fwf a w z q₀ r₀ r:=
 mem_restrictSupport_iff E
theorem fwl(a w z q₀ r₀:ℕ):Monotone (fwg E a w z q₀ r₀):=by
 intro r s hrs F hF
 refine afD.mpr fun x hx=> ?_
 obtain⟨hx,hh,hz,hj,ht⟩:=afB.mp (afD.mp hF x hx)
 exact afB.mpr ⟨hx,hh,hz,hj,ht.trans_le hrs⟩
theorem fwj(hn:F≠0):F∈fwg E a w z q₀ r₀ r↔
  F.totalDegree≤a∧idx F≤w∧bgm.bgp F≤z∧aeA F≤q₀∧afz r₀ F<r:=by
 rw[afD]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight (rate r₀) y)
   refine⟨Finset.sup_le fun x hx=>(afB.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(afB.mp (h x hx)).2.1,?_,?_,?_⟩
   · exact Finset.sup_le fun x hx=>(bgm.aem x).le.trans (afB.mp (h x hx)).2.2.1
   · exact Finset.sup_le fun x hx=>(aem x).le.trans (afB.mp (h x hx)).2.2.2.1
   rw[afz,weightedTotalDegree,hg]
   exact(afB.mp (h x hx)).2.2.2.2
 rintro ⟨ha,hw,hz,hq,hr⟩ x hx
 exact afB.mpr ⟨(le_totalDegree hx).trans ha,(agZ Fin.val F _ hx).trans hw,
  (bgm.aem x).symm.le.trans ((agZ bgm.tag F _ hx).trans hz),
  (aem x).symm.le.trans ((agZ tag F _ hx).trans hq),
  (agZ (rate r₀) F _ hx).trans_lt hr⟩
instance fwi:Module.Finite E (fwg E a w z q₀ r₀ r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem fwo(E:Type)[Field E](a w z q₀ r₀ r:ℕ):
  finrank E (fwg E a w z q₀ r₀ r)=(fwf a w z q₀ r₀ r).card:=by
 rw[fwg,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end aaa.aag
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
open aaa.aab
variable{a b c d e f g h i j l m n p q r s t u v w z q₀ r₀:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def fwb(H:MvPolynomial Coord E)(a w z q₀ r₀ r:ℕ):=
 fwg E (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (r-afz r₀ H)
def fwh(φ:MvPolynomial Coord E →ₐ[E] L)(a w z q₀ r₀ r:ℕ):=
 (fwg E a w z q₀ r₀ r).map φ.toLinearMap
instance fwp:Module.Finite E (fwh φ a w z q₀ r₀ r):=by
 unfold fwh
 infer_instance
theorem fwm(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:bgm.bgp H=2)(hz:2≤z)(hq:aeA H=r₀)(hv:r₀≤q₀):
  H*F∈fwg E a w z q₀ r₀ r↔F∈fwb H a w z q₀ r₀ r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[fwj (mul_ne_zero hh he),fwb,fwj he,totalDegree_mul_of_isDomain hh he,
  idx,afz,aeA,bgm.bgp,aia _ hh he,aia _ hh he,aia _ hh he,aia _ hh he]
 simp only[idx,afz,aeA,bgm.bgp] at ht hu hq ⊢
 omega
theorem fwk(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:bgm.bgp H=2)(hz:2≤z)(hq:aeA H=r₀)(hv:r₀≤q₀)
  (r:ℕ):fwg E a w z q₀ r₀ r⊓LinearMap.ker φ.toLinearMap =
   (fwb H a w z q₀ r₀ r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈fwg E a w z q₀ r₀ r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(fwm hh hb hu ht hz hq hv).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(fwm hh hb hu ht hz hq hv).mpr hG,dvd_mul_right _ G⟩
theorem fwn(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:bgm.bgp H=2)(hz:2≤z)(hq:aeA H=r₀)(hv:r₀≤q₀)
  (r:ℕ):finrank E (fwh φ a w z q₀ r₀ r)+(fwf (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (r-afz r₀ H)).card =
   (fwf a w z q₀ r₀ r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (fwg E a w z q₀ r₀ r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,fwk hp hh hb hu ht hz hq hv,ahM _ hx,
  fwb,fwo,fwo] at hg
 exact hg
end
section
open aaa.aab
variable{a b c d e f g h i j l m n p q r s t u v w z q₀ r₀:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def fwc(a w z q₀ r₀ q t:ℕ):=(bgQ.ayn a w z q₀).filter (fun x=>aqL r₀ x+q=t)
theorem fwe(a w z q₀ r₀ q t:ℕ):
  (fwf a w z q₀ r₀ (t+1-q)).card=(fwf a w z q₀ r₀ (t-q)).card+(fwc a w z q₀ r₀ q t).card:=by
 have he:fwf a w z q₀ r₀ (t+1-q)=fwf a w z q₀ r₀ (t-q) ∪ fwc a w z q₀ r₀ q t:=by
  ext x
  by_cases hx:x∈bgQ.ayn a w z q₀<;>simp[fwc,fwf,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem fwq(φ:MvPolynomial Coord E →ₐ[E] L)(a w z q₀ r₀:ℕ):
  Monotone (fwh φ a w z q₀ r₀):=
 fun _ _ hrs=>Submodule.map_mono (fwl a w z q₀ r₀ hrs)
theorem fwr(φ:MvPolynomial Coord E →ₐ[E] L)(a w z q₀ r₀:ℕ):
  fwh φ a w z q₀ r₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((fwj he).mp hF).2.2.2.2
 rw[hz,map_zero]
 exact zero_mem _
def aaQ(a w z q₀ r₀ b u q t:ℕ):=(fwc a w z q₀ r₀ 0 t).card-(fwc (a-b) (w-u) (z-2) (q₀-r₀) r₀ q t).card
theorem bil(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:bgm.bgp H=2)(hz:2≤z)(hq:aeA H=r₀)(hv:r₀≤q₀)(t:ℕ):
  finrank E (fwh φ a w z q₀ r₀ (t+1))=finrank E (fwh φ a w z q₀ r₀ t)+
   aaQ a w z q₀ r₀ H.totalDegree (idx H) (afz r₀ H) t ∧
  (fwc (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (afz r₀ H) t).card≤(fwc a w z q₀ r₀ 0 t).card:=by
 have hm:=Submodule.finrank_mono (fwq φ a w z q₀ r₀ (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=fwn hp hh hb hu ht hz hq hv t
 have h₂:=fwn hp hh hb hu ht hz hq hv (t+1)
 have he:=fwe a w z q₀ r₀ 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[fwe,he] at h₂
 unfold aaQ
 omega
def afr(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z q₀ r₀ t:ℕ):=
 aab.ahN l (fwh φ a w z q₀ r₀ t)
theorem biv(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z q₀ r₀:ℕ):
  Monotone (afr φ l a w z q₀ r₀):=fun _ _ ht=>afg le_rfl (fwq φ a w z q₀ r₀ ht)
theorem biw(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z q₀ r₀:ℕ):afr φ l a w z q₀ r₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[afr,fwr] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(ag5.mp hP).2 i
instance bis:Module.Finite E (afr φ l a w z q₀ r₀ t):=ahP
theorem biu(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:bgm.bgp H=2)(hz:2≤z)(hq:aeA H=r₀)(hv:r₀≤q₀)(l t:ℕ):
  finrank E (afr φ l a w z q₀ r₀ (t+1))=finrank E (afr φ l a w z q₀ r₀ t)+
   (l+1)*aaQ a w z q₀ r₀ H.totalDegree (idx H) (afz r₀ H) t:=by
 rw[afr,afr,ahO,ahO,(bil hp hh hb hu ht hz hq hv t).1,mul_add]
end
end aaa.aag
end
end
end DoubleStrip
section DoubleInterpolation
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
theorem bhY(H:ahI k):bgm.bgp (toE H)=bgm.bgp H:=by
 unfold bgm.bgp weightedTotalDegree
 rw[ahK]
theorem bhX(H:ahI k):aeA (toE H)=aeA H:=by
 unfold aeA weightedTotalDegree
 rw[ahK]
theorem bib(ht:bgm.bgp H=2)(hu:Raw.index H=6)(hq:aeA H=r₀):
  afz r₀ (toE H)=2*r₀:=by
 have h₁:bgm.bgp (toE H)=2:=(bhY H).trans ht
 have h₂:aeA (toE H)=r₀:=(bhX H).trans hq
 have h₃:idx (toE H)=6:=(ajo H).trans hu
 have hm:∀x∈(toE H).support,x 2+x 3≤r₀:=by
  intro x hx
  rw[←aem]
  exact(agZ tag _ _ hx).trans h₂.le
 have hu':∀x∈(toE H).support,2*x 2+3*x 3≤6:=by
  intro x hx
  have he:ord x≤6:=(agZ Fin.val _ _ hx).trans h₃.le
  rw[ad8] at he
  omega
 have he:2≤r₀:=by
  rw[←h₁]
  exact Finset.sup_le fun x hx=>by rw[bgm.aem];have:=hm x hx;omega
 apply le_antisymm
 · refine Finset.sup_le fun x hx=> ?_
   change aqL r₀ x≤_
   rw[fR0];have:=hm x hx;have:=hu' x hx;split<;>omega
 have hz:aeA (toE H)≤afz r₀ (toE H)/2:=by
  refine Finset.sup_le fun x hx=> ?_
  rw[aem]
  have hx':aqL r₀ x≤afz r₀ (toE H):=agZ _ _ _ hx
  rw[fR0] at hx'
  split at hx'<;>omega
 omega
theorem bir(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈bgs k l a w z q₀):
  aab.project k φ P∈afr φ l a w z q₀ r₀ (w+1):=by
 obtain⟨hd,hf⟩:=bk1.mp hP
 refine ag5.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[ahR]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply afD.mpr
 intro x hx
 rw[Raw.ahK] at hx
 obtain⟨ha,hw,hz,hq⟩:=bgQ.inside.mp (bk3.mp (hf i) _ hx)
 refine afB.mpr ⟨ha,hw,hz,hq,?_⟩
 rw[fR0];rw[ad8] at hw;split<;>omega
structure bgn(b u L h l a w z q₀ r₀ m e δ c:ℕ):Prop where
 ajs:bim b u a w z q₀ r₀ m e δ
 aaR:a≤l
 whole:L+131071*(a-b)≤ajr (131071+h) L m e
 extra:biq l a w z q₀ r₀ b u (ajr (131071+h) L m e) h δ c <
  bip l a w z q₀ r₀ b u (ajr (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem fv9(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H=2)(hQ:aeA H=r₀)
  (hp:∀P∈bgs k l a w z q₀,π P∈bgs k l a w z q₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:bgn H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ r₀ m e δ c)
  (ht: ∑t∈range (w+1),
   aaQ a w z q₀ r₀ H.totalDegree (Raw.index H) (afz r₀ (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈afr φ l a w z q₀ r₀ (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤2∧aeA H≤r₀ from ⟨le_rfl,le_rfl,hZ.le,hQ.le⟩)
 have h₁:=bgo hh hD hM.aaR hh' hp hf hc hM.ajs hM.whole hM.extra
 have hr (t:ℕ):=biu hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width)
  ((bhY H).trans hZ) hM.ajs.cap ((bhX H).trans hQ) hM.ajs.joint l t
 simp_rw [ajn,ajo] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) hZ hQ bgw
  (biw φ l a w z q₀ r₀) (biv φ l a w z q₀ r₀)
  (fun _=>bis) (fun t _=>hr t)
  (fun P hP=>bir φ (afg le_rfl bgv (bgw hP))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end aaa.aag
end
end
end DoubleInterpolation
end
section
section DoubleRowThree
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
open Biv
def fRZ(r c d:ℕ):=2*c+(if r=2 then 2 else 3)*d
def fR1(w z p r t:ℕ):=(aru w).filter fun x=>
 x.2.2.1≤z∧x.2.1+x.2.2.1≤p∧fRZ r x.2.1 x.2.2.1=t
theorem fR2:(b,c,d,s)∈fR1 w z p r t↔
  b+2*c+3*d+s=w∧d≤z∧c+d≤p∧fRZ r c d=t:=by
 rw[fR1,mem_filter,art]
def weight(a w z p r t:ℕ):= ∑x∈fR1 w z p r t,(a+1-atb x)
theorem aA1(a w z p r q t:ℕ):
  (fwc a w z p r q t).card=if q≤t then weight a w z p r (t-q) else 0:=by
 by_cases hq:q≤t
 · rw[ite_eq_left hq]
   let f (x:Shape):=if x 3≤z∧x 2+x 3≤p∧aqL r x+q=t then 1 else 0
   have he:(fwc a w z p r q t).card= ∑x∈adI.entries a w w,f x:=by
    have he:fwc a w z p r q t=(adI.entries a w w).filter
      (fun x=>x 3≤z∧x 2+x 3≤p∧aqL r x+q=t):=by
     ext x
     simp only[fwc,mem_filter,bgQ.inside,entry,ad8]
     omega
    rw[he];simp[f]
   rw[he,weight,fR1,sum_filter]
   refine aG8 a w _ _ fun b c d s _=> ?_
   have hw (i:ℕ):aqL r (vec i b c d)=fRZ r c d:=by rw[fR0];rfl
   simp only[f,hw]
   change (∑_∈range (a+1-(b+c+d)),if d≤z∧c+d≤p∧fRZ r c d+q=t then 1 else 0) =
    if d≤z∧c+d≤p∧fRZ r c d=t-q then a+1-(b+c+d) else 0
   simp[show(fRZ r c d+q=t)=(fRZ r c d=t-q) from propext (by omega)]
 · rw[ite_eq_right hq,card_eq_zero]
   exact eq_empty_of_forall_notMem fun x hx=>
    hq (by rw[←(mem_filter.mp hx).2];exact Nat.le_add_left ..)
theorem a4V{k:ℕ}{f:ℕ→ℕ}(h:∀j<n,2*f j+2*j=k+(n-1)):
  2*∑j∈range n,f j=n*k:=by
 have he: ∑j∈range n,(2*f j+2*j)= ∑_∈range n,(k+(n-1)):=
  sum_congr rfl fun j hj=>h j (mem_range.mp hj)
 rw[sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑j∈range n,j),
  sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
 exact Nat.add_right_cancel he
theorem a4Q(m k:ℕ):
  ∑i∈range m,(k+1+2*i)=m*(k+m):=by
 rw[sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum,
  mul_comm 2 (∑i∈range m,i),sum_range_id_mul_two]
 cases m with
 | zero=>simp
 | succ m=>rw[Nat.succ_sub_one];ring
def start(p t:ℕ):=max (t%2) (t-2*p)
def length(z p t:ℕ):=(min z (t/3)+2-start p t)/2
def bhE(p t i:ℕ):=start p t+2*i
def bhF(p t i:ℕ):=(t-3*bhE p t i)/2
def fR4(w p t:ℕ)(x:ℕ×ℕ):Cell:=
 (x.2,bhF p t x.1,bhE p t x.1,w-t-x.2)
theorem fR5(p t:ℕ):(start p t)%2=t%2:=by
 unfold start;omega
theorem bhI(hi:i<length z p t):
  bhE p t i≤z∧bhF p t i+bhE p t i≤p∧2*bhF p t i+3*bhE p t i=t:=by
 unfold length at hi
 have hh:t≤start p t+2*p:=by unfold start;omega
 have:=fR5 p t
 unfold bhF bhE
 omega
theorem fR6(hd:d≤z)(hp:c+d≤p)(ht:2*c+3*d=t):
  (d-start p t)/2<length z p t∧bhE p t ((d-start p t)/2)=d ∧
  bhF p t ((d-start p t)/2)=c:=by
 have hs:start p t≤d:=by unfold start;omega
 have:=fR5 p t
 unfold length bhF bhE
 omega
theorem bhK(a w z p t:ℕ):
  weight a w z p 3 t =
   ∑i∈range (length z p t),∑j∈range (w+1-t),(a+1-(j+bhF p t i+bhE p t i)):=by
 symm
 rw[←sum_product',weight]
 refine sum_bij' (fun x _=>fR4 w p t x) (fun y _=>((y.2.2.1-start p t)/2,y.1))
  ?_ ?_ ?_ ?_ (fun _ _=>rfl)
 · rintro ⟨i,j⟩ hij
   simp only[mem_product,mem_range] at hij
   rw[fR4,fR2]
   have he:=bhI hij.1
   exact⟨by simp only;omega,he⟩
 · rintro ⟨b,c,d,s⟩ h
   rw[fR2] at h
   obtain⟨he,hz,hp,ht⟩:=h
   change 2*c+3*d=t at ht
   exact mem_product.mpr ⟨mem_range.mpr (fR6 hz hp ht).1,mem_range.mpr (by omega)⟩
 · rintro ⟨i,j⟩ _
   simp only[fR4,bhE,Prod.mk.injEq,and_true];omega
 · rintro ⟨b,c,d,s⟩ h
   rw[fR2] at h
   obtain⟨he,hz,hp,ht⟩:=h
   change 2*c+3*d=t at ht
   obtain⟨_,hh,hg⟩:=fR6 hz hp ht
   simp only[fR4,hh,hg,Prod.mk.injEq,true_and];omega
def bhS(a w z p t:ℕ):=
 (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w)/2
theorem bhH(ha:w≤a)(z p t:ℕ):
  weight a w z p 3 t=bhS a w z p t:=by
 rw[bhK]
 have hs:∀i<length z p t,
   2*(∑j∈range (w+1-t),(a+1-(j+bhF p t i+bhE p t i))) =
    (w+1-t)*(2*a+1+start p t-w+1+2*i):=by
  intro i hi
  refine a4V fun j hj=> ?_
  have h:=bhI hi
  have he:bhE p t i=start p t+2*i:=rfl
  omega
 have he:
   2*(∑i∈range (length z p t),∑j∈range (w+1-t),(a+1-(j+bhF p t i+bhE p t i))) =
    (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w):=by
  rw[mul_sum,sum_congr rfl (fun i hi=>hs i (mem_range.mp hi)),←mul_sum,a4Q,
   mul_assoc,show 2*a+1+start p t-w+length z p t=2*a+1+start p t+length z p t-w by omega]
 rw[bhS,←he,Nat.mul_div_cancel_left _ (by decide)]
end aaa.aag
end
end
end DoubleRowThree
section DoubleRowTwo
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
open Biv
def bhC(w z t:ℕ):=min (w-t) (min z (t/2))+1
def fR3(w t:ℕ)(x:Σ _:ℕ,ℕ):Cell:=
 (x.2,t/2-x.1,x.1,w-t-x.1-x.2)
theorem bhQ(ht:t≤w)(he:t%2=0)(hp:t≤2*p)(a z:ℕ):
  weight a w z p 2 t =
   ∑i∈range (bhC w z t),∑j∈range (w-t-i+1),(a+1-(j+t/2)):=by
 symm
 rw[sum_sigma',weight]
 refine sum_bij' (fun x _=>fR3 w t x) (fun y _=>⟨y.2.2.1,y.1⟩)
  ?_ ?_ ?_ ?_ ?_
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,bhC] at hij
   rw[fR3,fR2]
   simp only[fRZ,ite_true];omega
 · rintro ⟨b,c,d,s⟩ h
   rw[fR2] at h
   simp only[fRZ,ite_true] at h
   simp only[mem_sigma,mem_range,bhC];omega
 · rintro ⟨i,j⟩ _
   rfl
 · rintro ⟨b,c,d,s⟩ h
   rw[fR2] at h
   simp only[fRZ,ite_true] at h
   simp only[fR3,Prod.mk.injEq,true_and];omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,bhC] at hij
   change a+1-(j+t/2)=a+1-(j+(t/2-i)+i)
   omega
def bew(m t n:ℤ):=
 n*(6*t*m+9*t+7+3*n*m-n^2-3*n*t-3*m^2)
def bhR(a w z p t:ℕ):=
 if t≤w∧t%2=0∧t≤2*p then
  (bew (w-t:ℕ) (a-t/2:ℕ) (bhC w z t)/6).toNat
 else 0
theorem fRY(ha:w≤a)(ht:t≤w)(he:t%2=0)(hi:i≤w-t):
  2*∑j∈range (w-t-i+1),(a+1-(j+t/2)) =
   (w-t-i+1)*(2*(a-t/2)+2-(w-t-i)):=by
 refine a4V fun j hj=> ?_
 omega
theorem families(ha:w≤a)(ht:t≤w)(he:t%2=0)(hn:n≤w-t+1):
  6*((∑i∈range n,∑j∈range (w-t-i+1),(a+1-(j+t/2)):ℕ):ℤ) =
   bew (w-t:ℕ) (a-t/2:ℕ) n:=by
 induction n with
 | zero=>simp[bew]
 | succ n ih=>
  have hg:(2:ℤ)*((∑j∈range (w-t-n+1),(a+1-(j+t/2)):ℕ):ℤ) =
    ((w-t-n:ℕ)+1:ℤ)*(2*(a-t/2:ℕ)+2-(w-t-n:ℕ):ℤ):=by
   have h:=congrArg (fun y:ℕ=>(y:ℤ)) (fRY ha ht he (i:=n) (by omega))
   rw[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (by omega:w-t-n≤2*(a-t/2)+2),
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
   exact h
  rw[Nat.cast_sub (show n≤w-t by omega)] at hg
  rw[sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
  unfold bew
  linear_combination 3*hg
theorem bhN(ha:w≤a)(z p t:ℕ):
  weight a w z p 2 t=bhR a w z p t:=by
 unfold bhR
 split
 · rename_i h
   obtain⟨ht,he,hp⟩:=h
   rw[bhQ ht he hp,←families ha ht he (n:=bhC w z t) (by unfold bhC;omega)]
   omega
 · rename_i h
   refine sum_eq_zero fun x hx=> ?_
   obtain⟨b,c,d,s⟩:=x
   rw[fR2] at hx
   simp only[fRZ,ite_true] at hx
   omega
def volume(a w z p r q t:ℕ):=
 if q≤t then if r=2 then bhR a w z p (t-q) else bhS a w z p (t-q) else 0
theorem volume_eq(ha:w≤a)(hr:r=2∨r=3)(z p q t:ℕ):
  (fwc a w z p r q t).card=volume a w z p r q t:=by
 rw[aA1,volume]
 rcases hr with rfl | rfl
 · rw[if_pos rfl,bhN ha]
 · rw[if_neg (by decide:¬ (3:ℕ)=2),bhH ha]
end aaa.aag
end
end
end DoubleRowTwo
end
