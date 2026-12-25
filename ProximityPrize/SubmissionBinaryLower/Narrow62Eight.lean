import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.WallMass12868
import ProximityPrize.SubmissionBinaryLower.GateShort41
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.le (.add (.add (.add (.add (.mul 764 (.v 0)) (.mul 5400 (.v 2))) (.mul 18374 (.v 3))) (.mul 0 (.v 4))) (.mul 0 (.v 5))) (.add (.add (.add (.sub (.mul 18374 (.k 1477460)) (.k 1)) (.mul 764 (.v 0))) (.mul 0 (.sub (.k 238080) (.sub (.v 1) (.k 5242874))))) (.mul 5400 (.v 2)))
private noncomputable def fz1:FQC.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.v 1) (.k 1048574)) (.v 4)) (.v 5)) (.mul 3 (.v 6))) (.mul 5 (.v 2)))
private noncomputable def fz2:FQC.R:=.le (.k 1477460) (.v 3)
private noncomputable def fz3:FQC.R:=.eq (.add (.add (.add (.v 4) (.v 5)) (.v 6)) (.v 2)) (.v 3)
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1,fz2,fz3],[1,0,18374,0]⟩]
private theorem fzk0:FQC.allOk 7 fzc0=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

section Batch68Narrow62Eight
set_option linter.all false

section UnitNarrow62Coord
section EarlierProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial
open scoped BigOperators Classical
variable {F : Type} [Field F]

theorem mix256add [CharP F 2] {a b : F[X]} (h : ∃ x : F[X], a = x^256)
    (g : ∃ y : F[X], b = y^256) : ∃ z : F[X], a+b = z^256 := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := g
  exact ⟨x+y, by rw [show (256 : ℕ) = 2^8 by decide, add_pow_char_pow _ _ 2]⟩

theorem mix256mul [CharP F 2] {a b : F[X]} (h : ∃ x : F[X], a = x^256)
    (g : ∃ y : F[X], b = y^256) : ∃ z : F[X], a*b = z^256 := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := g
  exact ⟨x*y, by rw [mul_pow]⟩

theorem indep256 {ι : Type} [Fintype ι] (w P : ι → F[X])
    (nn : ∀ j, P j ≠ 0)
    (sep : Function.Injective (fun j => (P j).natDegree % 256))
    (eq : (∑ j, (w j)^256*P j) = 0) : ∀ j, w j = 0 := by
  classical
  intro k
  by_contra n
  have ne : (Finset.univ.filter (fun i => w i ≠ 0)).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
  let deg := fun i => ((w i)^256 * P i).natDegree
  have md (i : ι) (h : w i ≠ 0) : deg i % 256 = (P i).natDegree % 256 := by
    unfold deg
    rw [natDegree_mul (pow_ne_zero _ h) (nn i), natDegree_pow]
    omega
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image _ deg ne
  have wi := (Finset.mem_filter.mp hi).2
  have e := congrArg (fun f : F[X] => f.coeff (deg i)) eq
  rw [finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
  · exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 256 wi) (nn i))) e
  · intro j _ hji
    by_cases wj : w j = 0
    · simp [wj]
    apply coeff_eq_zero_of_natDegree_lt
    have le := top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)
    apply lt_of_le_of_ne le
    intro same
    exact hji (sep (by dsimp only; rw [← md j wj, ← md i wi,same]))
  · simp

set_option maxHeartbeats 1000000 in
theorem indep9 (a b c d e f g h i A B C D E G H J K:F[X])
    (nn: A≠0 ∧ B≠0 ∧ C≠0 ∧ D≠0 ∧ E≠0 ∧ G≠0 ∧ H≠0 ∧ J≠0 ∧ K≠0)
    (sep:Function.Injective (fun j:Fin 9 =>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j %256))
    (eq:a^256*A+b^256*B+c^256*C+d^256*D+e^256*E+f^256*G+g^256*H+h^256*J+i^256*K=0):
    a=0∧b=0∧c=0∧d=0∧e=0∧f=0∧g=0∧h=0∧i=0 := by
  let P : Fin 9 → F[X] := ![A,B,C,D,E,G,H,J,K]
  let w : Fin 9 → F[X] := ![a,b,c,d,e,f,g,h,i]
  have nonzero : ∀ j, P j ≠ 0 := by
    simp [P,Fin.forall_fin_succ]
    exact nn
  have distinct : Function.Injective (fun j => (P j).natDegree % 256) := by
    have ident : (fun j => (P j).natDegree % 256) =
        (fun j:Fin 9 => ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,
          G.natDegree,H.natDegree,J.natDegree,K.natDegree] j %256) := by
      funext j
      fin_cases j <;> rfl
    rw [ident]
    exact sep
  have total : (∑ j, (w j)^256*P j) = 0 := by
    simpa [Fin.sum_univ_succ,w,P,add_assoc] using eq
  have h0 := indep256 w P nonzero distinct total
  exact ⟨h0 0,h0 1,h0 2,h0 3,h0 4,h0 5,h0 6,h0 7,h0 8⟩
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
end EarlierProof

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field
def coT62 : List BF64 := [elt 11514205241521327094, elt 13882058297921451800, elt 3523549151193694166, elt 17251925224209711922, elt 18424978675751467944, elt 2199721683974577723, elt 13937705101553825206]
def coV62 : List BF64 := [elt 8726280712008958303, elt 11029343062314147498, elt 17348851961250754092, elt 9917150692430176809, elt 7700410121209112377, elt 1108027264790146869]
def coW62 : List BF64 := [elt 17549120773025786521, elt 16448562884191515321, elt 6062244813411805756, elt 11220593152255590862, elt 8241460155509842265]
def coN62 : List BF64 := [elt 5416493476324243984, elt 8000060096150541630, elt 5900978283620214582, elt 12503627828839866642, elt 10759816446114113425, elt 11585814640840578162]
def coa62 : BF64 := elt 11677124383326883216
def cob62 : BF64 := elt 9576953425637492254
def coj62 : BF64 := elt 377910841720274611
def cok62 : List BF64 := [elt 14420655465752952238]
def com62 : BF64 := elt 1686471137281040391
def con62 : BF64 := elt 9846875927718274361
def coc62 : List BF64 := [elt 9365273550423700524, elt 12196315139988160447, elt 4351768033929145628, elt 13314419174675038603, elt 17020920402517488704, elt 1]
def cod62 : BF64 := elt 2050277389904451117
def cog62 : BF64 := elt 18073301694001084946
def coh62 : BF64 := elt 6602781286094946561
def cou62 : List BF64 := [elt 14507540657468855355, elt 9605351795903344506, elt 12650599774402462991, elt 6999958194050891920, elt 11585076597524068211, elt 5720810528518376241, elt 1]

private theorem rowT62 : sq low6 =
    plus (plus coT62 (scale coj62 low6)) (shift 8 cok62) := by decide +kernel
private theorem rowN62 : sq coT62 =
    plus (plus coN62 (scale com62 coT62)) (scale con62 low6) := by decide +kernel
private theorem rowV62 : high6 =
    plus (plus (plus coV62 (scale coa62 low6)) (scale cob62 coT62)) (shift 8 coc62) := by decide +kernel
private theorem rowW62 : sq high6 =
    plus (plus (plus (plus coW62 (scale coh62 coV62)) (scale cod62 low6))
      (scale cog62 coT62)) (shift 8 cou62) := by decide +kernel

variable {F : Type} [Field F] [CharP F 2] [IsAlgClosed F]
private theorem const256 (z:F) : ∃ q : F[X], C z = q^256 := by
  obtain ⟨q,e⟩ := IsAlgClosed.exists_pow_nat_eq z (n:=256) (by decide)
  exact ⟨C q, by rw [← map_pow,e]⟩

theorem coordExplicit62 (η : BF64 →+* F) :
    let L:= linear η low6
    let R:=linear η high6
    ∃ T V W N a b j k m n c d g h u t : F[X],
    T.natDegree=64 ∧ V.natDegree=32 ∧ W.natDegree=16 ∧ N.natDegree≤32 ∧
    a≠0 ∧ b≠0 ∧ (d-a*h)≠0 ∧ a.natDegree=0 ∧ b.natDegree=0 ∧ d.natDegree=0 ∧
    g.natDegree=0 ∧ h.natDegree=0 ∧ (∃x,a=x^256) ∧ (∃x,b=x^256) ∧
    (∃x,j=x^256) ∧ (∃x,k=x^256) ∧ (∃x,m=x^256) ∧ (∃x,n=x^256) ∧
    (∃x,c=x^256) ∧ (∃x,d=x^256) ∧ (∃x,g=x^256) ∧ (∃x,h=x^256) ∧
    (∃x,u=x^256) ∧ (∃x,t=x^256) ∧
    L^2 = T + j*L + k ∧ T^2 = N + m*T+n*L+t ∧
    R= V + a*L+b*T+c ∧ R^2= W+h*V+d*L+g*T+u ∧
    T=linear η coT62 ∧
    V=linear η coV62 ∧
    W=linear η coW62 ∧
    N=linear η coN62 ∧
    a=C (η coa62) ∧
    b=C (η cob62) ∧
    j=C (η coj62) ∧
    k=(linear η cok62)^256 ∧
    m=C (η com62) ∧
    n=C (η con62) ∧
    c=(linear η coc62)^256 ∧
    d=C (η cod62) ∧
    g=C (η cog62) ∧
    h=C (η coh62) ∧
    u=(linear η cou62)^256 ∧
    t=0 := by
  let σ : BF64 →+* F[X] := C.comp η
  have nz {c : BF64} (n : c ≠ 0) : σ c ≠ 0 :=
    C_ne_zero.mpr ((map_ne_zero η).mpr n)
  refine ⟨linear η coT62, linear η coV62, linear η coW62, linear η coN62,
    σ coa62, σ cob62, σ coj62, (linear η cok62)^256, σ com62, σ con62,
    (linear η coc62)^256, σ cod62, σ cog62, σ coh62, (linear η cou62)^256, 0,
    linear_degree η coT62 6 (by decide) (by decide +kernel),
    linear_degree η coV62 5 (by decide) (by decide +kernel),
    linear_degree η coW62 4 (by decide) (by decide +kernel),
    linear_degree_le η coN62 5 (by decide),
    nz (by decide +kernel), nz (by decide +kernel), ?_,
    natDegree_C _, natDegree_C _, natDegree_C _, natDegree_C _, natDegree_C _,
    const256 _,const256 _,const256 _,⟨_,rfl⟩,const256 _,const256 _,⟨_,rfl⟩,
    const256 _,const256 _,const256 _,⟨_,rfl⟩,⟨0,by simp⟩,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [← map_mul,← map_sub]
    exact nz (by decide +kernel)
  · change (B6444Field.leval σ low6 Polynomial.X)^2 = _
    rw [← B6444Field.lsq,rowT62,B6444Field.lplus,B6444Field.lplus,B6444Field.lscale,B6444Field.lshift]
    rfl
  · change (B6444Field.leval σ coT62 Polynomial.X)^2 = _
    rw [← B6444Field.lsq,rowN62,B6444Field.lplus,B6444Field.lplus,B6444Field.lscale,B6444Field.lscale,add_zero]
    rfl
  · change B6444Field.leval σ high6 Polynomial.X = _
    rw [rowV62,B6444Field.lplus,B6444Field.lplus,B6444Field.lplus,B6444Field.lscale,B6444Field.lscale,B6444Field.lshift]
    rfl
  · change (B6444Field.leval σ high6 Polynomial.X)^2 = _
    rw [← B6444Field.lsq,rowW62,B6444Field.lplus,B6444Field.lplus,B6444Field.lplus,B6444Field.lplus,B6444Field.lscale,B6444Field.lscale,B6444Field.lscale,B6444Field.lshift]
    rfl

theorem coord62 (η : BF64 →+* F) :
    let L:= linear η low6
    let R:=linear η high6
    ∃ T V W N a b j k m n c d g h u t : F[X],
    T.natDegree=64 ∧ V.natDegree=32 ∧ W.natDegree=16 ∧ N.natDegree≤32 ∧
    a≠0 ∧ b≠0 ∧ (d-a*h)≠0 ∧ a.natDegree=0 ∧ b.natDegree=0 ∧ d.natDegree=0 ∧
    g.natDegree=0 ∧ h.natDegree=0 ∧ (∃x,a=x^256) ∧ (∃x,b=x^256) ∧
    (∃x,j=x^256) ∧ (∃x,k=x^256) ∧ (∃x,m=x^256) ∧ (∃x,n=x^256) ∧
    (∃x,c=x^256) ∧ (∃x,d=x^256) ∧ (∃x,g=x^256) ∧ (∃x,h=x^256) ∧
    (∃x,u=x^256) ∧ (∃x,t=x^256) ∧
    L^2 = T + j*L + k ∧ T^2 = N + m*T+n*L+t ∧
    R= V + a*L+b*T+c ∧ R^2= W+h*V+d*L+g*T+u := by
  obtain ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss,_⟩ := coordExplicit62 η
  exact ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
end UnitNarrow62Coord

section UnitNarrow62Grid
set_option maxRecDepth 9200
set_option maxHeartbeats 3200000
set_option autoImplicit false

namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]

def Power62 (a : F[X]) := ∃ z : F[X], a = z^256
private theorem Power62.add {a b : F[X]} (u:Power62 a) (v:Power62 b) : Power62 (a+b) :=
  mix256add u v
private theorem Power62.sub {a b : F[X]} (u:Power62 a) (v:Power62 b) : Power62 (a-b) := by
  rw [sub_eq_add_neg,CharTwo.neg_eq]
  exact u.add v
private theorem Power62.mul {a b : F[X]} (u:Power62 a) (v:Power62 b) : Power62 (a*b) :=
  mix256mul u v
private theorem Power62.pow (a : F[X]) : Power62 (a^256) := ⟨a,rfl⟩

private theorem independent62 {a b c d e f g h i : F[X]}
    (pa:Power62 a) (pb:Power62 b) (pc:Power62 c) (pd:Power62 d) (pe:Power62 e)
    (pf:Power62 f) (pg:Power62 g) (ph:Power62 h) (pi:Power62 i)
    (A B C D E G H J K:F[X])
    (nn: A≠0 ∧ B≠0 ∧ C≠0 ∧ D≠0 ∧ E≠0 ∧ G≠0 ∧ H≠0 ∧ J≠0 ∧ K≠0)
    (sep:Function.Injective (fun j:Fin 9 =>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j %256))
    (eq:a*A+b*B+c*C+d*D+e*E+f*G+g*H+h*J+i*K=0):
    a=0∧b=0∧c=0∧d=0∧e=0∧f=0∧g=0∧h=0∧i=0 := by
  obtain ⟨a,rfl⟩:=pa
  obtain ⟨b,rfl⟩:=pb
  obtain ⟨c,rfl⟩:=pc
  obtain ⟨d,rfl⟩:=pd
  obtain ⟨e,rfl⟩:=pe
  obtain ⟨f,rfl⟩:=pf
  obtain ⟨g,rfl⟩:=pg
  obtain ⟨h,rfl⟩:=ph
  obtain ⟨i,rfl⟩:=pi
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=indep9 a b c d e f g h i A B C D E G H J K nn sep eq
  simp

private theorem degrees62 (q v w:ℕ) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64) :
    Function.Injective (fun j:Fin 9 =>
      ![q,q+128,q+64,q+v,q+w,q+192,q+128+v,q+128+w,q+64+max v w] j %256) := by
  let P:Fin 9→ℕ:=![0,128,64,v,w,192,128+v,128+w,64+max v w]
  have pi:Function.Injective P:=by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [P] <;> omega
  have bd (j:Fin 9) : P j < 256 := by fin_cases j <;> simp [P] <;> omega
  have eq:![q,q+128,q+64,q+v,q+w,q+192,q+128+v,q+128+w,q+64+max v w] =
      fun j => q+P j:=by
    funext j
    fin_cases j <;> simp [P,add_assoc]
  intro i j h
  rw [eq] at h
  change (q+P i)%256=(q+P j)%256 at h
  have := bd i
  have := bd j
  apply pi
  omega

private theorem ndne62 {p:F[X]} {n:ℕ} (eq:p.natDegree=n) (h:0<n) : p≠0 := by
  intro z;rw [z,natDegree_zero] at eq;omega

noncomputable section
private def help62 (T V N E b : F[X]) := T*(V*E)+b*N*E^2

private theorem grid62 {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:D≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈:F[X]}
    (p₀:Power62 x₀) (p₁:Power62 x₁) (p₂:Power62 x₂)
    (p₃:Power62 x₃) (p₄:Power62 x₄) (p₅:Power62 x₅)
    (p₆:Power62 x₆) (p₇:Power62 x₇) (p₈:Power62 x₈)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+x₃*(V*E)+x₄*W+
      x₅*(a*L*T*E^2+help62 T V N E b)+
      x₆*(a*L*(V*E)-b*help62 T V N E b)+
      x₇*(a*L*W-G*help62 T V N E b)+
      x₈*(a*(T*W+G*N*E^2)-D*help62 T V N E b)=0):
    x₀=0∧x₁=0∧x₂=0∧x₃=0∧x₄=0∧x₅=0∧x₆=0∧x₇=0∧x₈=0 := by
  have ln:=ndne62 dl (by decide)
  have tn:=ndne62 dt (by decide)
  have vn:=ndne62 dv (by omega)
  have wn:=ndne62 dw (by omega)
  have e2:=pow_ne_zero 2 en
  let U:=help62 T V N E b
  have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+128:=by rw[natDegree_mul ln e2,d0,dl];omega
  have d2:(T*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul tn e2,d0,dt];omega
  have d3:(V*E).natDegree=2*E.natDegree+v:=by rw[natDegree_mul vn en,dv];omega
  have nlow (c:F[X]) (hc:c.natDegree=0):(c*N*E^2).natDegree≤2*E.natDegree+32 :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have du:U.natDegree=2*E.natDegree+64+v:=by
    have h:(T*(V*E)).natDegree=2*E.natDegree+64+v:=by
      rw[natDegree_mul tn (mul_ne_zero vn en),dt,d3];omega
    have:=nlow b db
    unfold U help62
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have un:=ndne62 du (by omega)
  have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+192:=by
    have h:(a*L*T*E^2).natDegree=2*E.natDegree+192:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
        natDegree_mul (mul_ne_zero an ln) tn,natDegree_mul an ln,d0,dt,da,dl];omega
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d6:(a*L*(V*E)-b*U).natDegree=2*E.natDegree+128+v:=by
    have h:(a*L*(V*E)).natDegree=2*E.natDegree+128+v:=by
      rw[natDegree_mul (mul_ne_zero an ln) (mul_ne_zero vn en),natDegree_mul an ln,da,dl,d3];omega
    have low:=natDegree_mul_le (p:=b) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d7:(a*L*W-G*U).natDegree=2*E.natDegree+128+w:=by
    have h:(a*L*W).natDegree=2*E.natDegree+128+w:=by
      rw[natDegree_mul (mul_ne_zero an ln) wn,natDegree_mul an ln,da,dl,dw];omega
    have low:=natDegree_mul_le (p:=G) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=2*E.natDegree+64+max v w:=by
    have h:(T*W).natDegree=2*E.natDegree+64+w:=by rw[natDegree_mul tn wn,dt,dw];omega
    have:=nlow G dG
    have h':(T*W+G*N*E^2).natDegree=2*E.natDegree+64+w:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    have ha:=natDegree_mul an (ndne62 h' (by omega))
    have hd:=natDegree_mul Dn un
    by_cases hv:v<w
    · rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
    rw[natDegree_sub_eq_right_of_natDegree_lt (by omega)];omega
  refine independent62 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨e2,mul_ne_zero ln e2,mul_ne_zero tn e2,mul_ne_zero vn en,wn,
      ndne62 d5 (by omega),ndne62 d6 (by omega),ndne62 d7 (by omega),ndne62 d8 (by omega)⟩ ?_ eq
  rw [d0,d1,d2,d3,dw,d5,d6,d7,d8]
  exact degrees62 _ _ _ vp vl wp wl nw ne lt

private theorem mid62 {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:D≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    (pa:Power62 a) (pb:Power62 b) (pD:Power62 D) (pG:Power62 G)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:Power62 x₀) (p₁:Power62 x₁) (p₂:Power62 x₂)
    (p₃:Power62 y₀) (p₄:Power62 y₁) (p₅:Power62 y₂)
    (p₆:Power62 z₀) (p₇:Power62 z₁) (p₈:Power62 z₂)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+y₀*(V*E)+z₀*W+
      (b*y₁+a*y₂+G*z₁+D*z₂)*(L*T*E^2)+
      y₁*(L*(V*E))+y₂*help62 T V N E b+
      z₁*(L*W)+z₂*(T*W+G*N*E^2)=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have pg:=(((pb.mul p₄).add (pa.mul p₅)).add (pG.mul p₇)).add (pD.mul p₈)
  have q:=grid62 en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dD dG
    (pa.mul p₀) (pa.mul p₁) (pa.mul p₂) (pa.mul p₃) (pa.mul p₆) pg p₄ p₇ p₈ (by linear_combination a*eq)
  obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q
  rw [r4,r7,r8,mul_zero,mul_zero,mul_zero,zero_add,add_zero,add_zero] at r
  exact ⟨(mul_eq_zero.mp r0).resolve_left an,(mul_eq_zero.mp r1).resolve_left an,
    (mul_eq_zero.mp r2).resolve_left an,(mul_eq_zero.mp r3).resolve_left an,r4,
    (mul_eq_zero.mp r).resolve_left an,(mul_eq_zero.mp r6).resolve_left an,r7,r8⟩

private theorem tri62 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:d-a*h≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:Power62 a) (pb:Power62 b) (pj:Power62 j) (pk:Power62 k) (pm:Power62 m)
    (pn:Power62 n) (pc:Power62 c) (pd:Power62 d) (pg:Power62 g) (ph:Power62 h)
    (pu:Power62 u) (pt:Power62 t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:Power62 x₀) (p₁:Power62 x₁) (p₂:Power62 x₂)
    (p₃:Power62 y₀) (p₄:Power62 y₁) (p₅:Power62 y₂)
    (p₆:Power62 z₀) (p₇:Power62 z₁) (p₈:Power62 z₂)
    (eq:(x₀+x₁*L+x₂*T)*E^2+(y₀+y₁*L+y₂*T)*R*E+(z₀+z₁*L+z₂*T)*R^2=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  have pB:Power62 (a*y₁+d*z₁):=(pa.mul p₄).add (pd.mul p₇)
  have pC:Power62 (b*y₂+g*z₂):=(pb.mul p₅).add (pg.mul p₈)
  have A0:Power62 (x₀+c*y₀+u*z₀+(a*y₁+d*z₁)*k+(b*y₂+g*z₂)*t):=
    (((p₀.add (pc.mul p₃)).add (pu.mul p₆)).add (pB.mul pk)).add (pC.mul pt)
  have A1:Power62 (x₁+c*y₁+u*z₁+(a*y₀+d*z₀)+(a*y₁+d*z₁)*j+(b*y₂+g*z₂)*n):=
    ((((p₁.add (pc.mul p₄)).add (pu.mul p₇)).add ((pa.mul p₃).add (pd.mul p₆))).add (pB.mul pj)).add (pC.mul pn)
  have A2:Power62 (x₂+c*y₂+u*z₂+(b*y₀+g*z₀)+(a*y₁+d*z₁)+(b*y₂+g*z₂)*m):=
    ((((p₂.add (pc.mul p₅)).add (pu.mul p₈)).add ((pb.mul p₃).add (pg.mul p₆))).add pB).add (pC.mul pm)
  have q:=mid62 en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dD dG
    pa pb (pd.sub (pa.mul ph)) (pg.sub (pb.mul ph)) A0 A1 A2
    (p₃.add (ph.mul p₆)) (p₄.add (ph.mul p₇)) (p₅.add (ph.mul p₈)) p₆ p₇ p₈ (by
      unfold help62
      rw [rw0,rv] at eq
      linear_combination eq-(a*y₁+d*z₁)*E^2*ll-(b*y₂+g*z₂)*E^2*tt)
  obtain ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩:=q
  simp only[mul_zero,add_zero] at r3 r4 r5
  rw [r3] at r0
  simp only[r3,r4,r5,mul_zero,zero_mul,add_zero] at r0 r1 r2
  exact ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩

theorem outer62 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:d-a*h≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:Power62 a) (pb:Power62 b) (pj:Power62 j) (pk:Power62 k) (pm:Power62 m)
    (pn:Power62 n) (pc:Power62 c) (pd:Power62 d) (pg:Power62 g) (ph:Power62 h)
    (pu:Power62 u) (pt:Power62 t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂:F[X])
    (rel:x₀^256*E^2+y₀^256*R*E+z₀^256*R^2+
       x₁^256*L*E^2+y₁^256*L*R*E+z₁^256*L*R^2+
       x₂^256*L^2*E^2+y₂^256*L^2*R*E+z₂^256*L^2*R^2=0):
    x₀=0∧y₀=0∧z₀=0∧x₁=0∧y₁=0∧z₁=0∧x₂=0∧y₂=0∧z₂=0:=by
  have pw:=Power62.pow (F:=F)
  have q:=tri62 en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    ((pw x₀).add (pk.mul (pw x₂))) ((pw x₁).add (pj.mul (pw x₂))) (pw x₂)
    ((pw y₀).add (pk.mul (pw y₂))) ((pw y₁).add (pj.mul (pw y₂))) (pw y₂)
    ((pw z₀).add (pk.mul (pw z₂))) ((pw z₁).add (pj.mul (pw z₂))) (pw z₂) (by
      rw [ll] at rel
      linear_combination rel)
  obtain ⟨x0,x1,x2,y0,y1,y2,z0,z1,z2⟩:=q
  simp only [x2,y2,z2,mul_zero,add_zero] at x0 x1 y0 y1 z0 z1
  exact ⟨eq_zero_of_pow_eq_zero x0,eq_zero_of_pow_eq_zero y0,eq_zero_of_pow_eq_zero z0,
    eq_zero_of_pow_eq_zero x1,eq_zero_of_pow_eq_zero y1,eq_zero_of_pow_eq_zero z1,
    eq_zero_of_pow_eq_zero x2,eq_zero_of_pow_eq_zero y2,eq_zero_of_pow_eq_zero z2⟩

open B6444Field B6407SeedResidue
theorem indep62 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (_cop:IsCoprime p e)
    (_lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (hi:max e.natDegree p.natDegree ≤ 55)
    (bad8:p.natDegree≠e.natDegree+8) (bad16:p.natDegree≠e.natDegree+16)
    (bad32:p.natDegree≠e.natDegree+32)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂:F[X])
    (rel:let L:=linear η low6;let r:=e*linear η high6+p
         a₀^256*e^2+b₀^256*r*e+c₀^256*r^2+
         a₁^256*L*e^2+b₁^256*L*r*e+c₁^256*L*r^2+
         a₂^256*L^2*e^2+b₂^256*L^2*r*e+c₂^256*L^2*r^2=0):
    a₀=0∧b₀=0∧c₀=0∧a₁=0∧b₁=0∧c₁=0∧a₂=0∧b₂=0∧c₂=0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss⟩:=coord62 η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=linear_degree η low6 7 degreeCheck67low6.1 degreeCheck67low6.2
  let V:=e*V₀+p
  let W:=e^2*W₀+p^2-h*p*e
  let v:=max 32 (p.natDegree-e.natDegree)
  let w:=max 16 (2*p.natDegree-2*e.natDegree)
  have dv:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul en (ndne62 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree<e.natDegree+32
    · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (ndne62 dw0 (by decide))
    rw[natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree<e.natDegree+8
      · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W
    unfold w at *
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L
    rw[rr]
    ring
  have rw0:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  exact outer62 en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel

private theorem peakDegrees62 (q v w r:ℕ)
    (vp:q<v+32) (vl:v<q+64) (wp:q<w+32) (wl:w<q+128)
    (nw:w≠q+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠q) (nu:w≠q) (dr:r=w∨r=max v w) :
    Function.Injective (fun j:Fin 9 =>
      ![q,q+128,q+64,v,w,q+192,128+v,128+w,64+r] j %256) := by
  have dr0:q<r+32 ∧ r<q+128 ∧ r≠q ∧ r≠q+64 ∧ w<r+64 ∧ v<r+64 ∧ r<w+64 ∧ r<v+64 := by omega
  clear dr
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
private theorem peakGrid62 {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈:F[X]}
    (p₀:Power62 x₀) (p₁:Power62 x₁) (p₂:Power62 x₂)
    (p₃:Power62 x₃) (p₄:Power62 x₄) (p₅:Power62 x₅)
    (p₆:Power62 x₆) (p₇:Power62 x₇) (p₈:Power62 x₈)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+x₃*(V*E)+x₄*W+
      x₅*(a*L*T*E^2+help62 T V N E b)+
      x₆*(a*L*(V*E)-b*help62 T V N E b)+
      x₇*(a*L*W-G*help62 T V N E b)+
      x₈*(a*(T*W+G*N*E^2)-D*help62 T V N E b)=0):
    x₀=0∧x₁=0∧x₂=0∧x₃=0∧x₄=0∧x₅=0∧x₆=0∧x₇=0∧x₈=0 := by
  have ln:=ndne62 dl (by decide)
  have tn:=ndne62 dt (by decide)
  have e2:=pow_ne_zero 2 en
  let U:=help62 T V N E b
  have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+128:=by rw[natDegree_mul ln e2,d0,dl]<;>omega
  have d2:(T*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul tn e2,d0,dt]<;>omega
  have d3:(V*E).natDegree=v:=by rw[natDegree_mul vn en,dv]<;>omega
  have nlow (c:F[X]) (hc:c.natDegree=0):(c*N*E^2).natDegree≤2*E.natDegree+32 :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have du:U.natDegree=64+v:=by
    have h:(T*(V*E)).natDegree=64+v:=by
      rw[natDegree_mul tn (mul_ne_zero vn en),dt,d3]<;>omega
    have:=nlow b db
    unfold U help62
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have un:=ndne62 du (by omega)
  have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+192:=by
    have h:(a*L*T*E^2).natDegree=2*E.natDegree+192:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
        natDegree_mul (mul_ne_zero an ln) tn,natDegree_mul an ln,d0,dt,da,dl]<;>omega
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d6:(a*L*(V*E)-b*U).natDegree=128+v:=by
    have h:(a*L*(V*E)).natDegree=128+v:=by
      rw[natDegree_mul (mul_ne_zero an ln) (mul_ne_zero vn en),natDegree_mul an ln,da,dl,d3]<;>omega
    have low:=natDegree_mul_le (p:=b) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d7:(a*L*W-G*U).natDegree=128+w:=by
    have h:(a*L*W).natDegree=128+w:=by
      rw[natDegree_mul (mul_ne_zero an ln) wn,natDegree_mul an ln,da,dl,dw]<;>omega
    have low:=natDegree_mul_le (p:=G) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  let r:=if D=0 then w else max v w
  have dr:r=w∨r=max v w:=by unfold r;split<;>simp
  have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=64+r:=by
    have h:(T*W).natDegree=64+w:=by rw[natDegree_mul tn wn,dt,dw]<;>omega
    have:=nlow G dG
    have h':(T*W+G*N*E^2).natDegree=64+w:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    have ha:=natDegree_mul an (ndne62 h' (by omega))
    by_cases Dn:D=0
    · unfold r;rw [if_pos Dn,Dn,zero_mul,sub_zero]<;>omega
    unfold r;rw[if_neg Dn]
    have hd:=natDegree_mul Dn un
    by_cases hv:v<w
    · rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)]<;>omega
    rw[natDegree_sub_eq_right_of_natDegree_lt (by omega)]<;>omega
  refine independent62 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨e2,mul_ne_zero ln e2,mul_ne_zero tn e2,mul_ne_zero vn en,wn,
      ndne62 d5 (by omega),ndne62 d6 (by omega),ndne62 d7 (by omega),ndne62 d8 (by omega)⟩ ?_ eq
  rw [d5,d6,d7,d8,d1,d2,d3,dw,d0]
  exact peakDegrees62 _ _ _ _ vp vl wp wl nw ne lt nl nv nu dr

private theorem peakMid62 {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    (pa:Power62 a) (pb:Power62 b) (pD:Power62 D) (pG:Power62 G)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:Power62 x₀) (p₁:Power62 x₁) (p₂:Power62 x₂)
    (p₃:Power62 y₀) (p₄:Power62 y₁) (p₅:Power62 y₂)
    (p₆:Power62 z₀) (p₇:Power62 z₁) (p₈:Power62 z₂)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+y₀*(V*E)+z₀*W+
      (b*y₁+a*y₂+G*z₁+D*z₂)*(L*T*E^2)+
      y₁*(L*(V*E))+y₂*help62 T V N E b+
      z₁*(L*W)+z₂*(T*W+G*N*E^2)=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have pg:=(((pb.mul p₄).add (pa.mul p₅)).add (pG.mul p₇)).add (pD.mul p₈)
  have q:=peakGrid62 en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
    (pa.mul p₀) (pa.mul p₁) (pa.mul p₂) (pa.mul p₃) (pa.mul p₆) pg p₄ p₇ p₈ (by linear_combination a*eq)
  obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q
  rw [r4,r7,r8,mul_zero,mul_zero,mul_zero,zero_add,add_zero,add_zero] at r
  exact ⟨(mul_eq_zero.mp r0).resolve_left an,(mul_eq_zero.mp r1).resolve_left an,
    (mul_eq_zero.mp r2).resolve_left an,(mul_eq_zero.mp r3).resolve_left an,r4,
    (mul_eq_zero.mp r).resolve_left an,(mul_eq_zero.mp r6).resolve_left an,r7,r8⟩

private theorem peakTri62 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:Power62 a) (pb:Power62 b) (pj:Power62 j) (pk:Power62 k) (pm:Power62 m)
    (pn:Power62 n) (pc:Power62 c) (pd:Power62 d) (pg:Power62 g) (ph:Power62 h)
    (pu:Power62 u) (pt:Power62 t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:Power62 x₀) (p₁:Power62 x₁) (p₂:Power62 x₂)
    (p₃:Power62 y₀) (p₄:Power62 y₁) (p₅:Power62 y₂)
    (p₆:Power62 z₀) (p₇:Power62 z₁) (p₈:Power62 z₂)
    (eq:(x₀+x₁*L+x₂*T)*E^2+(y₀+y₁*L+y₂*T)*R*E+(z₀+z₁*L+z₂*T)*R^2=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  have pB:Power62 (a*y₁+d*z₁):=(pa.mul p₄).add (pd.mul p₇)
  have pC:Power62 (b*y₂+g*z₂):=(pb.mul p₅).add (pg.mul p₈)
  have A0:Power62 (x₀+c*y₀+u*z₀+(a*y₁+d*z₁)*k+(b*y₂+g*z₂)*t):=
    (((p₀.add (pc.mul p₃)).add (pu.mul p₆)).add (pB.mul pk)).add (pC.mul pt)
  have A1:Power62 (x₁+c*y₁+u*z₁+(a*y₀+d*z₀)+(a*y₁+d*z₁)*j+(b*y₂+g*z₂)*n):=
    ((((p₁.add (pc.mul p₄)).add (pu.mul p₇)).add ((pa.mul p₃).add (pd.mul p₆))).add (pB.mul pj)).add (pC.mul pn)
  have A2:Power62 (x₂+c*y₂+u*z₂+(b*y₀+g*z₀)+(a*y₁+d*z₁)+(b*y₂+g*z₂)*m):=
    ((((p₂.add (pc.mul p₅)).add (pu.mul p₈)).add ((pb.mul p₃).add (pg.mul p₆))).add pB).add (pC.mul pm)
  have q:=peakMid62 en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
    pa pb (pd.sub (pa.mul ph)) (pg.sub (pb.mul ph)) A0 A1 A2
    (p₃.add (ph.mul p₆)) (p₄.add (ph.mul p₇)) (p₅.add (ph.mul p₈)) p₆ p₇ p₈ (by
      unfold help62
      rw [rw0,rv] at eq
      linear_combination eq-(a*y₁+d*z₁)*E^2*ll-(b*y₂+g*z₂)*E^2*tt)
  obtain ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩:=q
  simp only[mul_zero,add_zero] at r3 r4 r5
  rw [r3] at r0
  simp only[r3,r4,r5,mul_zero,zero_mul,add_zero] at r0 r1 r2
  exact ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩

theorem peakOuter62 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:Power62 a) (pb:Power62 b) (pj:Power62 j) (pk:Power62 k) (pm:Power62 m)
    (pn:Power62 n) (pc:Power62 c) (pd:Power62 d) (pg:Power62 g) (ph:Power62 h)
    (pu:Power62 u) (pt:Power62 t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂:F[X])
    (rel:x₀^256*E^2+y₀^256*R*E+z₀^256*R^2+
       x₁^256*L*E^2+y₁^256*L*R*E+z₁^256*L*R^2+
       x₂^256*L^2*E^2+y₂^256*L^2*R*E+z₂^256*L^2*R^2=0):
    x₀=0∧y₀=0∧z₀=0∧x₁=0∧y₁=0∧z₁=0∧x₂=0∧y₂=0∧z₂=0:=by
  have pw:=Power62.pow (F:=F)
  have q:=peakTri62 en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    ((pw x₀).add (pk.mul (pw x₂))) ((pw x₁).add (pj.mul (pw x₂))) (pw x₂)
    ((pw y₀).add (pk.mul (pw y₂))) ((pw y₁).add (pj.mul (pw y₂))) (pw y₂)
    ((pw z₀).add (pk.mul (pw z₂))) ((pw z₁).add (pj.mul (pw z₂))) (pw z₂) (by
      rw [ll] at rel
      linear_combination rel)
  obtain ⟨x0,x1,x2,y0,y1,y2,z0,z1,z2⟩:=q
  simp only [x2,y2,z2,mul_zero,add_zero] at x0 x1 y0 y1 z0 z1
  exact ⟨eq_zero_of_pow_eq_zero x0,eq_zero_of_pow_eq_zero y0,eq_zero_of_pow_eq_zero z0,
    eq_zero_of_pow_eq_zero x1,eq_zero_of_pow_eq_zero y1,eq_zero_of_pow_eq_zero z1,
    eq_zero_of_pow_eq_zero x2,eq_zero_of_pow_eq_zero y2,eq_zero_of_pow_eq_zero z2⟩


end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
end UnitNarrow62Grid

section UnitNarrow62Eight
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section

theorem coeffSquare62 (p : F[X]) (n : ℕ) :
 (p^2).coeff n = if 2 ∣ n then (p.coeff (n/2))^2 else 0 := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
   rw [add_pow_char _ _ 2, coeff_add, hp, hq, coeff_add, add_pow_char _ _ 2]
   split <;>simp
 | monomial j x =>
   rw [← C_mul_X_pow_eq_monomial,mul_pow,←pow_mul,←map_pow,C_mul_X_pow_eq_monomial,
     C_mul_X_pow_eq_monomial]
   by_cases h : j*2=n
   · subst n
     simp [coeff_monomial, Finsupp.single_apply]
   · rw [coeff_monomial,Finsupp.single_apply,ite_eq_right h]
     split
     · rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (show j ≠ n/2 by omega)]
       simp
     · rfl

private def obstruction8 {K : Type} [Field K] (h w₀ w₁ w₂ w₃ w₄ : K) :=
 (((w₀^2+h^2*w₁)^2+h^6*w₂)^2+h^14*w₃)^2+h^30*w₄

private theorem bad8Num :
 obstruction8 coh62 (atIndex coW62 0) (atIndex coW62 1) (atIndex coW62 2)
  (atIndex coW62 3) (atIndex coW62 4) ≠ 0 := by decide +kernel

private theorem vanish8 (h x₀ x₁ x₂ x₃ : F) :
 obstruction8 h (h*x₀) (x₀^2+h*x₁) (x₁^2+h*x₂) (x₂^2+h*x₃) (x₃^2)=0 := by
 unfold obstruction8
 have h1 : (h*x₀)^2+h^2*(x₀^2+h*x₁)=h^3*x₁ := by
  rw [mul_pow,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h2 : (h^3*x₁)^2+h^6*(x₁^2+h*x₂)=h^7*x₂ := by
  rw [mul_pow,←pow_mul,show 3*2=6 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h3 : (h^7*x₂)^2+h^14*(x₂^2+h*x₃)=h^15*x₃ := by
  rw [mul_pow,←pow_mul,show 7*2=14 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,mul_pow,←pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]

private theorem obstruct8 (η : BF64 →+* F) (A : F[X]) (da : A.natDegree≤8) :
 0 < (linear η coW62+A^2-C (η coh62)*A).natDegree := by
 by_contra! lo
 have step (n : ℕ) : η (atIndex coW62 n) = (A^2).coeff (2^n) + η coh62*A.coeff (2^n) := by
  have hi := coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0 < 2^n by positivity))
  rw [coeff_sub,coeff_add,coeff_linear,coeff_C_mul] at hi
  have t := eq_sub_of_add_eq (sub_eq_zero.mp hi)
  rw [t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
 have no := (map_ne_zero η).mpr bad8Num
 simp only [obstruction8,map_add,map_mul,map_pow,step,coeffSquare62] at no
 apply no
 norm_num [coeff_eq_zero_of_natDegree_lt (da.trans_lt (show 8<16 by decide))]
 exact vanish8 _ _ _ _ _

theorem quotBound62 (A B e p : F[X]) (d:ℕ)
 (de : e≠0) (dp : p.natDegree≤e.natDegree+d) (hB:B.natDegree≤e.natDegree)
 (eq : B+e*A=p) : A.natDegree≤d := by
 by_cases an:A=0
 ·simp [an]
 have t : e*A = p-B := eq_sub_of_add_eq' eq
 have h := natDegree_sub_le p B
 rw [←t,natDegree_mul de an] at h
 omega

theorem decompose62 (e p : F[X]) (he : 0<e.natDegree) :
 ∃ A B : F[X],B.natDegree < e.natDegree ∧ B+e*A=p := by
 exact ⟨p/e,p%e,natDegree_mod_lt p (by omega),EuclideanDomain.mod_add_div _ _⟩

private theorem degree8 (η : BF64 →+* F) {e p:F[X]} (he : 0<e.natDegree)
 (dp : p.natDegree ≤ e.natDegree+8) :
 2*e.natDegree < (e^2*linear η coW62+p^2-C (η coh62)*p*e).natDegree := by
 obtain ⟨A,B,bl,ef⟩ := decompose62 e p he
 have en : e≠0 := by intro z;rw [z,natDegree_zero] at he;omega
 have da := quotBound62 A B e p _ en dp bl.le ef
 have o := obstruct8 η A da
 have nz : linear η coW62 + A^2 - C (η coh62)*A ≠0 := by
  intro z;rw [z,natDegree_zero] at o;omega
 have h := natDegree_mul (pow_ne_zero 2 en) nz
 rw [natDegree_pow] at h
 have t : (B^2-C (η coh62)*B*e).natDegree≤2*e.natDegree := by
   apply (natDegree_sub_le _ _).trans
   rw [natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
 have eq : e^2*linear η coW62+p^2-C (η coh62)*p*e =
   e^2*(linear η coW62+A^2-C (η coh62)*A)+(B^2-C (η coh62)*B*e) := by
  rw [← ef,add_pow_char _ _ 2];ring
 rw [eq,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega

theorem eight62 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (_cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (hi:max e.natDegree p.natDegree ≤ 55)
    (gap : p.natDegree=e.natDegree+8)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂:F[X])
    (rel:let L:=linear η low6;let r:=e*linear η high6+p
         a₀^256*e^2+b₀^256*r*e+c₀^256*r^2+
         a₁^256*L*e^2+b₁^256*L*r*e+c₁^256*L*r^2+
         a₂^256*L^2*e^2+b₂^256*L^2*r*e+c₂^256*L^2*r^2=0):
    a₀=0∧b₀=0∧c₀=0∧a₁=0∧b₁=0∧c₁=0∧a₂=0∧b₂=0∧c₂=0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=coordExplicit62 η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=linear_degree η low6 7 degreeCheck67low6.1 degreeCheck67low6.2
  let V:=e*V₀+p
  let W:=e^2*W₀+p^2-h*p*e
  have nz : V₀≠0 := by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv : V.natDegree=e.natDegree+32 := by
    have k:=natDegree_mul en nz
    unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have low : 2*e.natDegree < W.natDegree := by
    unfold W
    rw [w₀,h₀]
    exact degree8 η (by omega) gap.le
  have high : W.natDegree ≤ 2*e.natDegree+16 := by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_pow];omega)) (by rw [natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  let w := W.natDegree-2*e.natDegree
  have dw : W.natDegree=2*e.natDegree+w := by unfold w;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L
    rw[rr]
    ring
  have rw0:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  exact outer62 en dl dt dv dw dn (by decide) (by decide)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
end UnitNarrow62Eight
end Batch68Narrow62Eight

section Batch68GateFourth41
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem fixed_tests_sum48 {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m≤ J+s) (hi:b≤ m) (n:ℕ) (g:R→ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (B6402RegularSystem.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  B6402RegularSystem.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace Fourth41
private theorem g2_src_early:
  affineMoments 1048575 3304 27048 3305 =
   ![5463165,12033531440,0,12618054212932280,31270692853199422910,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_mid:
  affineMoments 1048575 3304 27048 27047 =
   ![83918604,1202634051920,0,1261051865386473944,22841223250138937421050,0,0,0]:=by
 apply extendPairReceipt 1048575 3304 27048 3305 11871 0 3304 0 3305 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_full:
  affineMoments 1048575 3304 27048 27048 =
   ![83921908,1202723415208,0,1261145569490731988,22843757665046804737118,0,0,0]:=by
 rw[show (27048:ℕ)=27047+1 by decide,momentsNext,g2_src_mid]
 decide +kernel
private theorem g2_src_moments:
  moments 1048575 3304 27048 =
   (83921908,1202723415208,1261145569490731988,22843757665046804737118):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 3303 27043 3304 =
   ![5459860,12022611720,0,12606604072993140,31232861590840504350,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_mid:
  affineMoments 1048575 3303 27043 27042 =
   ![83878343,1201827050972,0,1260205664473136019,22821653193135811804974,0,0,0]:=by
 apply extendPairReceipt 1048575 3303 27043 3304 11869 0 3303 0 3304 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_full:
  affineMoments 1048575 3303 27043 27043 =
   ![83881646,1201916370698,0,1260299322899373216,22824185904298118086248,0,0,0]:=by
 rw[show (27043:ℕ)=27042+1 by decide,momentsNext,g2_cof_mid]
 decide +kernel
private theorem g2_cof_moments:
  moments 1048575 3303 27043 =
   (83881646,1201916370698,1260299322899373216,22824185904298118086248):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
private theorem g2_loc_4192_1550:
  rankKerD 9187 3304=234784932542∧localMoment 9187 3304=1713200392435498:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_4192_1549:
  rankKerD 9187 3303=234725419678∧localMoment 9187 3303=1712677428437002:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3595_1549:
  rankKerD 9186 3303=234670177725∧localMoment 9186 3303=1712119846476772:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3060_1550:
  rankKerD 9569 3304=256376583505∧localMoment 9569 3304=1935267223028090:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3058_1549:
  rankKerD 9567 3303=256195642548∧localMoment 9567 3303=1933467349055202:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_2998_1549:
  rankKerD 9185 3303=234614942379∧localMoment 9185 3303=1711562385900346:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3850_1550:
  rankKerD 11887 3304=408077621792∧localMoment 11887 3304=3705279065306098:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3847_1549:
  rankKerD 11884 3303=407750904490∧localMoment 11884 3303=3701353226567810:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 18374*A6430+764*(regular f).card+0*238080+5400*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 9187
 else if f.k i=1 then 9187
 else if f.k i=2 then (if i∈regular f then 9569 else 9187)
 else 11887
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 382 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3304:ℤ)*(T+1)-q*localMoment m 3304 -
  ((rankKerD (m-k) 3303:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3303)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 9187 0 +
 (n₁:ℤ)*gate2LocalCost q T H 9187 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 9187 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 9569 2 +
 (n₃:ℤ)*gate2LocalCost q T H 11887 3
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=548637909*q
 ((W+1)*(((T:ℤ)+1)*83921908-q*1202723415208) -
  (((T:ℤ)+1)*1261145569490731988-q*22843757665046804737118)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*83881646-q*1201916370698) -
  (((T:ℤ)-H+1)*1260299322899373216-q*22824185904298118086248)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 9569 3304 382 27047:ℤ)*((T:ℤ)+3304*H+1))
def gate2EncodedMargin (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -14524673427893263960472+46019449032429162*t+121222131613667036*n₀+60607587501111036*n₁ -52690388016228540*n₃+292847130168*nₑ
  else
   -14524050268178193461348+46019445509400030*t+121222472805560708*n₀+60607933333328760*n₁ -52685556607746276*n₃+643319116956*nₑ
 else
  if upper=false then
   -29049346829316809250058+92038897980976678*t+242444263006379474*n₀+121215174891751380*n₁ -105380775936417602*n₃+585694260336*nₑ
  else
   -29048100509886668251810+92038890934918414*t+242444945390166818*n₀+121215866556186828*n₁ -105371113119453074*n₃+1286638233912*nₑ
theorem gate2_exact_endpoint (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  gate2ExactMargin q (18374*A6430-1+764*(nᵣ:ℤ)+0*(238080-t)+5400*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  gate2EncodedMargin q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[gate2ExactMargin,gate2EncodedMargin,gate2GroupedCost,gate2LocalCost,feeRows,A6430,
   g2_loc_4192_1550.1,g2_loc_4192_1550.2,g2_loc_4192_1549.1,g2_loc_4192_1549.2,
   g2_loc_3595_1549.1,g2_loc_3595_1549.2,
   g2_loc_3060_1550.1,g2_loc_3060_1550.2,g2_loc_3058_1549.1,g2_loc_3058_1549.2,
   g2_loc_2998_1549.1,g2_loc_2998_1549.2,
   g2_loc_3850_1550.1,g2_loc_3850_1550.2,g2_loc_3847_1549.1,g2_loc_3847_1549.2,part] <;>
  ring
private theorem gate2_endpoint_positive (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
  (hp:0<q) (hi:H≤42*q)
  (p0:0<gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
  (p1:0<gate2ExactMargin q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
  0<gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ =
   ((42*(q:ℤ))-H)*gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
   (H:ℤ)*gate2ExactMargin q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold gate2ExactMargin gate2GroupedCost gate2LocalCost
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ):=Int.natCast_nonneg H
 have h2:0≤42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)∨0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def Gate2Pass (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ∧
 0<gate2EncodedMargin q true t n₀ n₁ n₃ nₑ
theorem gate2_failure_bounds (q:ℕ) (hq:q=1∨q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃≤ t) (hv:n₃≤85200) (hfail: ¬Gate2Pass q t n₀ n₁ n₃ nₑ):
  1000*t+1317*(n₀+n₁)≤315700000+1145*n₃:=by
 have result:1000*t+1317*(n₀+n₁)≤315700000+1145*n₃:=by
  unfold Gate2Pass at hfail
  push Not at hfail
  by_cases h0:0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
  ·have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
  ·have h1:gate2EncodedMargin q false t n₀ n₁ n₃ nₑ≤0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
 exact result
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤40263 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤548776677*q) ∧
  weightedSupportDegree Q wY≤42814997543 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(9187:ℤ)*((Az z).card-(A6430:ℤ))≤275884000)
private theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*27047≤ W) (r:q*27047≤ T+1):
  (linearDimension 1048575 W 3304 q T 27047 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*83921908-q*1202723415208) -
    (((T:ℤ)+1)*1261145569490731988-q*22843757665046804737118):=by
 have ss:=dimension_eq_moments 1048575 W 3304 q T 27047 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[g2_src_moments] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤ W) (hT:H≤ T)
  (h:1048575*27042≤ W-WF) (r:q*27042≤ T-H+1):
  (linearDimension 1048575 (W-WF) 3303 q (T-H) 27042 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*83881646-q*1201916370698) -
    (((T:ℤ)-H+1)*1260299322899373216-q*22824185904298118086248):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 3303 q (T-H) 27042 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[g2_cof_moments] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem generic_regular_capture_cleared_6430
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1≤ s) (hH:H≤ T)
  (x:I' ↪ K') (y:I'→K'[X]) (hy: ∀ i,(y i).natDegree≤ q)
  (k m b:I'→ℕ) (reg:R'→I') (br:R'→ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i∧br r=extra)
  (marks: ∀ i,b i≠0 → ∃ r,reg r=i∧br r=b i)
  (fc:KerDIdx w WF 1→K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤ Fintype.card R'*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q w+2*extra*R₀.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈Az then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty→I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) hae
 have deg:=B6407MixedTotal.resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le td
 exact cleared_from_solution hw hs x y reg (Empty.elim:Empty→I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem gate2_local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
  (∑ i:I,gate2LocalCost q T H (gate2Depth f i) (f.k i)) =
   gate2GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   gate2LocalCost q T H (gate2Depth f i) (f.k i) =
   (if i∈s0 then gate2LocalCost q T H 9187 0 else 0) +
   (if i∈s1 then gate2LocalCost q T H 9187 1 else 0) +
   (if i∈s2e then gate2LocalCost q T H 9187 2 else 0) +
   (if i∈s2r then gate2LocalCost q T H 9569 2 else 0) +
   (if i∈s3 then gate2LocalCost q T H 11887 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,gate2Depth]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem gate2_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5651500)
  (Az:Finset I) (many:A6430≤ Az.card) (forced:three f ⊆ Az)
  (gapLo:0≤ G_val f.WF f.k Az):
  gate2Weight f < ∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:ℕ):ℤ) =
    (if i∈regular f then (764:ℤ) else 0) +
    (if i∈three f then (5400:ℤ) else 0) +
    (if i∈Az then (18374:ℤ)+(if f.k i=0 then 0 else 0)+(if f.k i=1 then 0 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,gate2Depth]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,gate2Miss]
 have hsum:((∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:ℕ):ℤ) =
   764*((regular f).card:ℤ)+5400*((three f).card:ℤ)+18374*(Az.card:ℤ) +
   0*((Az.filter fun i=> f.k i=0).card:ℤ) +
   0*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=> 3≤ f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=> 3≤ f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have hapart:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3≤ f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3≤ f.k i then 1 else 0)=1:=by
   intro i _;have:=kcap i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=> f.k i=0).card:ℤ) -
    ((Az.filter fun i=> f.k i=1).card:ℤ)-3*((Az.filter fun i=> f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(gate2Weight f:ℤ) =
   18374*A6430-1+764*((regular f).card:ℤ) +
    0*(238080-((f.WF-5242874:ℕ):ℤ))+5400*((three f).card:ℤ):=by
  unfold gate2Weight A6430
  omega
 apply Int.ofNat_lt.mp
 rw[hsum,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)≤ Az.card at many
 have hA:(1477460:ℤ)≤(Az.card:ℤ):=by exact_mod_cast many
 have hpartZ:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[← ha3];exact_mod_cast hapart
 have hA6430:(A6430:ℤ)=1477460:=rfl
 rw[hA6430]
 have hwfZ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[hwfZ]
 exact Int.not_le.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f7 ProximityPrize.SubmissionBinaryLower.fzk0 0 ⟨ζ,gapLo,hA,hpartZ,trivial⟩
private theorem gate2_rooms_aux (wf nr n₃:ℕ) (hwfLo:5242874≤ wf) (hwfHi:wf≤5651500)
  (hnr:2097152-239900-255599≤ nr):
  let W:=18374*1477460+764*nr+0*238080+5400*n₃-0*(wf-5242874)-1
  1048575*27047≤ W∧1048575*27042≤ W-wf∧wf≤ W:=by
 dsimp only;omega
private theorem gate2_wmax_aux (wf nr n₃ Wq:ℕ) (hwfLo:5242874≤ wf) (hwfHi:wf≤5651500)
  (hn₃:n₃≤85200)
  (hwt:Wq+764*nr ≤
   (18374*1477460+764*nr+0*238080+5400*n₃-0*(wf-5242874)-1) +
    3304*(wf-1048574)):
  Wq≤42814997543:=by
 omega
theorem gate2_either_cert_or_plane {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5651500)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (h3:count f.k 3≤ f.WF-5242874)
  (pCap:count f.k 0+count f.k 1≤239900+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤255599)
  (vCap:(three f).card≤85200)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0≤ G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)≤83500):
  Gate2Certificate u₀ u₁ q S P Az ∨
   (1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤315700000+1145*count f.k 3):=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2∧i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs
  exact hs
 by_cases hpass:Gate2Pass q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 ·left
  let H:=mixed q f.F
  let T:=548637909*q
  let W:=gate2Weight f
  have hWint:(W:ℤ) =
    18374*A6430-1+764*((regular f).card:ℤ) +
    0*(238080-((f.WF-5242874:ℕ):ℤ))+5400*(count f.k 3:ℤ):=by
   dsimp only[W,gate2Weight,A6430]
   rw[h3eq]
   omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<gate2ExactMargin q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,← hWint,zero_mul,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<gate2ExactMargin q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_left rfl,← hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<gate2ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=
   gate2_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3≤255599:=by rw[← h3eq];exact evCap
  have hRegLo:2097152-239900-255599≤(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*27047≤ T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*27042≤ T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    gate2LocalCost q T H (gate2Depth f i) (f.k i) =
     (Fintype.card (Seeds (gate2Depth f i) 3304 q T):ℤ) -
      Fintype.card (Seeds (gate2Depth f i-f.k i) 3303 q (T-H)):=by
   have hd:gate2Depth f i≤11887:=by unfold gate2Depth;split_ifs<;>omega
   have hr1:q*(3304+2*gate2Depth f i)≤ T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(3303+2*(gate2Depth f i-f.k i))≤ T-H+1:=by
    have:=Nat.sub_le (gate2Depth f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=seeds_exact (gate2Depth f i) 3304 q T hr1
   have b:=seeds_exact (gate2Depth f i-f.k i) 3303 q (T-H) hr2
   unfold gate2LocalCost
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(linearDimension_bounds wY W 3304 q T 27047 (by decide) hsr).1
  have hhigh:=(linearDimension_bounds wY (W-f.WF) 3303 q (T-H) 27042 (by decide) hcr).2
  have hse:=gate2_src_linear_eq W q T hsr hrt
  have hce:=gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):gate2Depth f r.val=9569:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[gate2Depth,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 3304 382 27047 (T+3304*H))) =
     (regular f).card*(feeRows 9569 3304 382 27047*(T+3304*H+1)):=by
   exact fixed_tests_sum48 9569 3304 382 27047 (T+3304*H) (by decide)
    (by decide) _ (fun r:R=> gate2Depth f r.val) hRcard hRdepth
  have hsurp:
    (∑ i,Fintype.card (Seeds (gate2Depth f i) 3304 q T)) +
     (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 3304 382 27047 (T+3304*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 3303 q (T-H) 27042) <
    Fintype.card (TotalSlots wY W 3304 q T 27047) +
     ∑ i,Fintype.card (Seeds (gate2Depth f i-f.k i) 3303 q (T-H)):=by
   rw[f.fw,hTestsSum]
   have hlin:(linearDimension wY (W-f.WF) 3303 q (T-H) 27042 2:ℤ) +
     2*((∑ i,gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 9569 3304 382 27047:ℤ)*((T:ℤ)+3304*H+1)) <
     (linearDimension wY W 3304 q T 27047 1:ℤ):=by
    rw[gate2_local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 3303 q (T-H) 27042 2:ℤ)+_ <
     (linearDimension 1048575 W 3304 q T 27047 1:ℤ)
    rw[hse,hce]
    unfold gate2ExactMargin at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 9569 3304 382 27047*(T+3304*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 9569 3304 382 27047:ℤ)*((T:ℤ)+3304*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=generic_regular_capture_cleared_6430
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3304) (q:=q) (T:=T) (H:=H) (J:=27047)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
   (Subtype.val:R→I) (fun _=> 382) (regular f) 382
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[gate2Miss,hr]⟩
    ·exact (hi (by simp[gate2Miss,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) hsurp
  have hEcard:E.card≤2097152*(42*q):=by
   have hRle:Fintype.card R≤2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤548776677*q:=by
   intro j a
   have:T+3304*H≤548776677*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:weightedSupportDegree Q wY≤42814997543:=by
   have h1:weightedSupportDegree Q wY+764*(regular f).card ≤
     W+3304*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i)
    (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(9187:ℤ)*((Az z).card-(A6430:ℤ))≤275884000:=by
   intro z hz
   have hsite (i:I):
     (18374:ℤ)+3304*B6402ResidualGap.charge (f.k i) +
      (if i∈three f then (5400:ℤ) else 0) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder gate2Depth at o
    unfold B6402ResidualGap.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=charge_gap_identity f kcap (Az z)
   have hgg:=gapHi z hz
   rw[← hcg] at hgg
   have hfl:wY-1≤ f.WF:=f.lower
   have hintW:(weightedSupportDegree Q wY:ℤ)+764*((regular f).card:ℤ) ≤
     (18374*A6430-1+764*((regular f).card:ℤ) +
      0*(238080-((f.WF-5242874:ℕ):ℤ))+5400*((three f).card:ℤ)) +
     3304*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at hsumL ⊢
   change _≤(275884000:ℤ)
   dsimp only[A6430] at hintW ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact gate2_failure_bounds q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end Fourth41
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end Batch68GateFourth41
