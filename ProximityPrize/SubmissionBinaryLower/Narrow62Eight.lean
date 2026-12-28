import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.Joint32Lift71
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.MassCancelG69
import ProximityPrize.SubmissionBinaryLower.GridPlusG69
import ProximityPrize.SubmissionBinaryLower.AffineRank71
set_option Elab.async false
set_option linter.all false
section UnitNarrow62Coord
section EarlierProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial
open scoped BigOperators Classical
variable {F : Type} [Field F]

theorem u2Q [CharP F 2] {a b : F[X]} (h : ∃ x : F[X], a = x^256)
    (g : ∃ y : F[X], b = y^256) : ∃ z : F[X], a+b = z^256 := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := g
  exact ⟨x+y, by rw [show (256 : ℕ) = 2^8 by decide, add_pow_char_pow _ _ 2]⟩

theorem uAiU [CharP F 2] {a b : F[X]} (h : ∃ x : F[X], a = x^256)
    (g : ∃ y : F[X], b = y^256) : ∃ z : F[X], a*b = z^256 := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := g
  exact ⟨x*y, by rw [mul_pow]⟩

theorem uCOC {ι : Type} [Fintype ι] (w P : ι → F[X])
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
  have h0 := uCOC w P nonzero distinct total
  exact ⟨h0 0,h0 1,h0 2,h0 3,h0 4,h0 5,h0 6,h0 7,h0 8⟩
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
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
private theorem u34 (z:F) : ∃ q : F[X], C z = q^256 := by
  obtain ⟨q,e⟩ := IsAlgClosed.exists_pow_nat_eq z (n:=256) (by decide)
  exact ⟨C q, by rw [← map_pow,e]⟩

theorem uASq (η : BF64 →+* F) :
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
    udv η coT62 6 (by decide) (by decide +kernel),
    udv η coV62 5 (by decide) (by decide +kernel),
    udv η coW62 4 (by decide) (by decide +kernel),
    ujC η coN62 5 (by decide),
    nz (by decide +kernel), nz (by decide +kernel), ?_,
    natDegree_C _, natDegree_C _, natDegree_C _, natDegree_C _, natDegree_C _,
    u34 _,u34 _,u34 _,⟨_,rfl⟩,u34 _,u34 _,⟨_,rfl⟩,
    u34 _,u34 _,u34 _,⟨_,rfl⟩,⟨0,by simp⟩,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [← map_mul,← map_sub]
    exact nz (by decide +kernel)
  · change (ucw.leval σ low6 Polynomial.X)^2 = _
    rw [← ucw.lsq,rowT62,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lshift]
    rfl
  · change (ucw.leval σ coT62 Polynomial.X)^2 = _
    rw [← ucw.lsq,rowN62,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,add_zero]
    rfl
  · change ucw.leval σ high6 Polynomial.X = _
    rw [rowV62,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lshift]
    rfl
  · change (ucw.leval σ high6 Polynomial.X)^2 = _
    rw [← ucw.lsq,rowW62,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lscale,ucw.lshift]
    rfl

theorem uBhp (η : BF64 →+* F) :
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
  obtain ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss,_⟩ := uASq η
  exact ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Coord

section UnitNarrow62Grid
set_option maxRecDepth 9200
set_option maxHeartbeats 3200000
set_option autoImplicit false

namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]

def udn (a : F[X]) := ∃ z : F[X], a = z^256
private theorem udn.add {a b : F[X]} (u:udn a) (v:udn b) : udn (a+b) :=
  u2Q u v
private theorem udn.sub {a b : F[X]} (u:udn a) (v:udn b) : udn (a-b) := by
  rw [sub_eq_add_neg,CharTwo.neg_eq]
  exact u.add v
private theorem udn.mul {a b : F[X]} (u:udn a) (v:udn b) : udn (a*b) :=
  uAiU u v
private theorem udn.pow (a : F[X]) : udn (a^256) := ⟨a,rfl⟩

private theorem uAz8 {a b c d e f g h i : F[X]}
    (pa:udn a) (pb:udn b) (pc:udn c) (pd:udn d) (pe:udn e)
    (pf:udn f) (pg:udn g) (ph:udn h) (pi:udn i)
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

private theorem uBky (q v w:ℕ) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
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
    (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
    (p₃:udn x₃) (p₄:udn x₄) (p₅:udn x₅)
    (p₆:udn x₆) (p₇:udn x₇) (p₈:udn x₈)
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
  refine uAz8 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨e2,mul_ne_zero ln e2,mul_ne_zero tn e2,mul_ne_zero vn en,wn,
      ndne62 d5 (by omega),ndne62 d6 (by omega),ndne62 d7 (by omega),ndne62 d8 (by omega)⟩ ?_ eq
  rw [d0,d1,d2,d3,dw,d5,d6,d7,d8]
  exact uBky _ _ _ vp vl wp wl nw ne lt

private theorem mid62 {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:D≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    (pa:udn a) (pb:udn b) (pD:udn D) (pG:udn G)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
    (p₃:udn y₀) (p₄:udn y₁) (p₅:udn y₂)
    (p₆:udn z₀) (p₇:udn z₁) (p₈:udn z₂)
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
    (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
    (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
    (pu:udn u) (pt:udn t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
    (p₃:udn y₀) (p₄:udn y₁) (p₅:udn y₂)
    (p₆:udn z₀) (p₇:udn z₁) (p₈:udn z₂)
    (eq:(x₀+x₁*L+x₂*T)*E^2+(y₀+y₁*L+y₂*T)*R*E+(z₀+z₁*L+z₂*T)*R^2=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  have pB:udn (a*y₁+d*z₁):=(pa.mul p₄).add (pd.mul p₇)
  have pC:udn (b*y₂+g*z₂):=(pb.mul p₅).add (pg.mul p₈)
  have A0:udn (x₀+c*y₀+u*z₀+(a*y₁+d*z₁)*k+(b*y₂+g*z₂)*t):=
    (((p₀.add (pc.mul p₃)).add (pu.mul p₆)).add (pB.mul pk)).add (pC.mul pt)
  have A1:udn (x₁+c*y₁+u*z₁+(a*y₀+d*z₀)+(a*y₁+d*z₁)*j+(b*y₂+g*z₂)*n):=
    ((((p₁.add (pc.mul p₄)).add (pu.mul p₇)).add ((pa.mul p₃).add (pd.mul p₆))).add (pB.mul pj)).add (pC.mul pn)
  have A2:udn (x₂+c*y₂+u*z₂+(b*y₀+g*z₀)+(a*y₁+d*z₁)+(b*y₂+g*z₂)*m):=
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

theorem uBAX {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:d-a*h≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
    (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
    (pu:udn u) (pt:udn t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂:F[X])
    (rel:x₀^256*E^2+y₀^256*R*E+z₀^256*R^2+
       x₁^256*L*E^2+y₁^256*L*R*E+z₁^256*L*R^2+
       x₂^256*L^2*E^2+y₂^256*L^2*R*E+z₂^256*L^2*R^2=0):
    x₀=0∧y₀=0∧z₀=0∧x₁=0∧y₁=0∧z₁=0∧x₂=0∧y₂=0∧z₂=0:=by
  have pw:=udn.pow (F:=F)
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

open ucw uoI
theorem uAz7 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (_cop:IsCoprime p e)
    (_lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (hi:max e.natDegree p.natDegree ≤ 58)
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
    ll,tt,rr,ss⟩:=uBhp η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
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
  exact uBAX en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel


theorem uAz7_75 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (_cop:IsCoprime p e)
    (_lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (hi:p.natDegree < e.natDegree + 64)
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
    ll,tt,rr,ss⟩:=uBhp η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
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
  exact uBAX en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel

private theorem uCno (q v w r:ℕ)
    (vp:q<v+32) (vl:v<q+64) (wp:q<w+32) (wl:w<q+128)
    (nw:w≠q+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠q) (nu:w≠q) (dr:r=w∨r=max v w) :
    Function.Injective (fun j:Fin 9 =>
      ![q,q+128,q+64,v,w,q+192,128+v,128+w,64+r] j %256) := by
  have dr0:q<r+32 ∧ r<q+128 ∧ r≠q ∧ r≠q+64 ∧ w<r+64 ∧ v<r+64 ∧ r<w+64 ∧ r<v+64 := by omega
  clear dr
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
private theorem uCnw {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈:F[X]}
    (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
    (p₃:udn x₃) (p₄:udn x₄) (p₅:udn x₅)
    (p₆:udn x₆) (p₇:udn x₇) (p₈:udn x₈)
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
  refine uAz8 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨e2,mul_ne_zero ln e2,mul_ne_zero tn e2,mul_ne_zero vn en,wn,
      ndne62 d5 (by omega),ndne62 d6 (by omega),ndne62 d7 (by omega),ndne62 d8 (by omega)⟩ ?_ eq
  rw [d5,d6,d7,d8,d1,d2,d3,dw,d0]
  exact uCno _ _ _ _ vp vl wp wl nw ne lt nl nv nu dr

private theorem uCnx {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    (pa:udn a) (pb:udn b) (pD:udn D) (pG:udn G)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
    (p₃:udn y₀) (p₄:udn y₁) (p₅:udn y₂)
    (p₆:udn z₀) (p₇:udn z₁) (p₈:udn z₂)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+y₀*(V*E)+z₀*W+
      (b*y₁+a*y₂+G*z₁+D*z₂)*(L*T*E^2)+
      y₁*(L*(V*E))+y₂*help62 T V N E b+
      z₁*(L*W)+z₂*(T*W+G*N*E^2)=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have pg:=(((pb.mul p₄).add (pa.mul p₅)).add (pG.mul p₇)).add (pD.mul p₈)
  have q:=uCnw en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
    (pa.mul p₀) (pa.mul p₁) (pa.mul p₂) (pa.mul p₃) (pa.mul p₆) pg p₄ p₇ p₈ (by linear_combination a*eq)
  obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q
  rw [r4,r7,r8,mul_zero,mul_zero,mul_zero,zero_add,add_zero,add_zero] at r
  exact ⟨(mul_eq_zero.mp r0).resolve_left an,(mul_eq_zero.mp r1).resolve_left an,
    (mul_eq_zero.mp r2).resolve_left an,(mul_eq_zero.mp r3).resolve_left an,r4,
    (mul_eq_zero.mp r).resolve_left an,(mul_eq_zero.mp r6).resolve_left an,r7,r8⟩

private theorem uCnz {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
    (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
    (pu:udn u) (pt:udn t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
    (p₃:udn y₀) (p₄:udn y₁) (p₅:udn y₂)
    (p₆:udn z₀) (p₇:udn z₁) (p₈:udn z₂)
    (eq:(x₀+x₁*L+x₂*T)*E^2+(y₀+y₁*L+y₂*T)*R*E+(z₀+z₁*L+z₂*T)*R^2=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  have pB:udn (a*y₁+d*z₁):=(pa.mul p₄).add (pd.mul p₇)
  have pC:udn (b*y₂+g*z₂):=(pb.mul p₅).add (pg.mul p₈)
  have A0:udn (x₀+c*y₀+u*z₀+(a*y₁+d*z₁)*k+(b*y₂+g*z₂)*t):=
    (((p₀.add (pc.mul p₃)).add (pu.mul p₆)).add (pB.mul pk)).add (pC.mul pt)
  have A1:udn (x₁+c*y₁+u*z₁+(a*y₀+d*z₀)+(a*y₁+d*z₁)*j+(b*y₂+g*z₂)*n):=
    ((((p₁.add (pc.mul p₄)).add (pu.mul p₇)).add ((pa.mul p₃).add (pd.mul p₆))).add (pB.mul pj)).add (pC.mul pn)
  have A2:udn (x₂+c*y₂+u*z₂+(b*y₀+g*z₀)+(a*y₁+d*z₁)+(b*y₂+g*z₂)*m):=
    ((((p₂.add (pc.mul p₅)).add (pu.mul p₈)).add ((pb.mul p₃).add (pg.mul p₆))).add pB).add (pC.mul pm)
  have q:=uCnx en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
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

theorem uBAw {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
    (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
    (pu:udn u) (pt:udn t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂:F[X])
    (rel:x₀^256*E^2+y₀^256*R*E+z₀^256*R^2+
       x₁^256*L*E^2+y₁^256*L*R*E+z₁^256*L*R^2+
       x₂^256*L^2*E^2+y₂^256*L^2*R*E+z₂^256*L^2*R^2=0):
    x₀=0∧y₀=0∧z₀=0∧x₁=0∧y₁=0∧z₁=0∧x₂=0∧y₂=0∧z₂=0:=by
  have pw:=udn.pow (F:=F)
  have q:=uCnz en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dd dg dh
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



-- === 64.76 Director Overlay: H=64 3x4 grid (uBAw34, uAz7_76_34) ===
private theorem uAz8_12 {x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : F[X]}
    (p0 : udn x0) (p1 : udn x1) (p2 : udn x2) (p3 : udn x3)
    (p4 : udn y0) (p5 : udn y1) (p6 : udn y2) (p7 : udn y3)
    (p8 : udn z0) (p9 : udn z1) (p10 : udn z2) (p11 : udn z3)
    (P : Fin 12 → F[X])
    (nn : ∀ j, P j ≠ 0)
    (sep : Function.Injective (fun j : Fin 12 => (P j).natDegree % 256))
    (eq : x0 * P 0 + x1 * P 1 + x2 * P 2 + x3 * P 3 +
          y0 * P 4 + y1 * P 5 + y2 * P 6 + y3 * P 7 +
          z0 * P 8 + z1 * P 9 + z2 * P 10 + z3 * P 11 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧
    z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0 := by
  obtain ⟨a0, rfl⟩ := p0; obtain ⟨a1, rfl⟩ := p1; obtain ⟨a2, rfl⟩ := p2; obtain ⟨a3, rfl⟩ := p3
  obtain ⟨b0, rfl⟩ := p4; obtain ⟨b1, rfl⟩ := p5; obtain ⟨b2, rfl⟩ := p6; obtain ⟨b3, rfl⟩ := p7
  obtain ⟨c0, rfl⟩ := p8; obtain ⟨c1, rfl⟩ := p9; obtain ⟨c2, rfl⟩ := p10; obtain ⟨c3, rfl⟩ := p11
  let w : Fin 12 → F[X] := ![a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3]
  have hsum : (∑ j : Fin 12, (w j) ^ 256 * P j) = 0 := by
    rw [show (∑ j : Fin 12, (w j) ^ 256 * P j) =
      a0 ^ 256 * P 0 + a1 ^ 256 * P 1 + a2 ^ 256 * P 2 + a3 ^ 256 * P 3 +
      b0 ^ 256 * P 4 + b1 ^ 256 * P 5 + b2 ^ 256 * P 6 + b3 ^ 256 * P 7 +
      c0 ^ 256 * P 8 + c1 ^ 256 * P 9 + c2 ^ 256 * P 10 + c3 ^ 256 * P 11 by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, w,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      change a0 ^ 256 * P 0 + (a1 ^ 256 * P 1 + (a2 ^ 256 * P 2 + (a3 ^ 256 * P 3 +
        (b0 ^ 256 * P 4 + (b1 ^ 256 * P 5 + (b2 ^ 256 * P 6 + (b3 ^ 256 * P 7 +
        (c0 ^ 256 * P 8 + (c1 ^ 256 * P 9 + (c2 ^ 256 * P 10 + c3 ^ 256 * P 11)))))))))) = _
      ring]
    exact eq
  have hz := uCOC w P nn sep hsum
  have h0 : a0 = 0 := hz 0; have h1 : a1 = 0 := hz 1; have h2 : a2 = 0 := hz 2; have h3 : a3 = 0 := hz 3
  have h4 : b0 = 0 := hz 4; have h5 : b1 = 0 := hz 5; have h6 : b2 = 0 := hz 6; have h7 : b3 = 0 := hz 7
  have h8 : c0 = 0 := hz 8; have h9 : c1 = 0 := hz 9; have h10 : c2 = 0 := hz 10; have h11 : c3 = 0 := hz 11
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem uBky34 (q v w : ℕ)
    (vp : q < v + 32) (vl : v < q + 64) (wp : q < w + 32) (wl : w < q + 128)
    (nw : w ≠ q + 64) (ne : w ≠ v) (lt : w < v + 64) (nl : v < w + 64)
    (nv : v ≠ q) (nu : w ≠ q) :
    Function.Injective (fun j : Fin 12 =>
      ![q, q + 128, q + 64, q + 192, v, 128 + v, 64 + v, 192 + v,
        w, 128 + w, 64 + w, 192 + w] j % 256) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

private theorem grid62_34 {E L T V W N a b D G : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 128) (dt : T.natDegree = 64)
    (dv : V.natDegree + E.natDegree = v) (dw : W.natDegree = w)
    (dn : N.natDegree ≤ 32) (vn : V ≠ 0) (wn : W ≠ 0)
    (vp : 2 * E.natDegree < v + 32) (vl : v < 2 * E.natDegree + 64)
    (wp : 2 * E.natDegree < w + 32) (wl : w < 2 * E.natDegree + 128)
    (nw : w ≠ 2 * E.natDegree + 64) (ne : w ≠ v) (lt : w < v + 64) (nl : v < w + 64)
    (nv : v ≠ 2 * E.natDegree) (nu : w ≠ 2 * E.natDegree)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dD : D.natDegree = 0) (dG : G.natDegree = 0)
    {x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : F[X]}
    (p0 : udn x0) (p1 : udn x1) (p2 : udn x2) (p3 : udn x3)
    (p4 : udn y0) (p5 : udn y1) (p6 : udn y2) (p7 : udn y3)
    (p8 : udn z0) (p9 : udn z1) (p10 : udn z2) (p11 : udn z3)
    (eq : x0 * E ^ 2 + x1 * (L * E ^ 2) + x2 * (T * E ^ 2) + x3 * (L * T * E ^ 2) +
          y0 * (V * E) + y1 * (L * (V * E)) +
          y2 * (T * (V * E) + b * N * E ^ 2) +
          y3 * (L * T * (V * E) + a * N * E ^ 2 + b * L * N * E ^ 2) +
          z0 * W + z1 * (L * W) +
          z2 * (T * W + G * N * E ^ 2) +
          z3 * (L * T * W + D * N * E ^ 2 + G * L * N * E ^ 2) = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧
    z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0 := by
  have ln := ndne62 dl (by decide)
  have tn := ndne62 dt (by decide)
  have e2 := pow_ne_zero 2 en
  have d0 : (E ^ 2).natDegree = 2 * E.natDegree := natDegree_pow E 2
  have d1 : (L * E ^ 2).natDegree = 2 * E.natDegree + 128 := by rw [natDegree_mul ln e2, d0, dl]; omega
  have d2 : (T * E ^ 2).natDegree = 2 * E.natDegree + 64 := by rw [natDegree_mul tn e2, d0, dt]; omega
  have d3 : (L * T * E ^ 2).natDegree = 2 * E.natDegree + 192 := by
    rw [natDegree_mul (mul_ne_zero ln tn) e2, natDegree_mul ln tn, d0, dl, dt]; omega
  have d4 : (V * E).natDegree = v := by rw [natDegree_mul vn en]; omega
  have d5 : (L * (V * E)).natDegree = 128 + v := by rw [natDegree_mul ln (mul_ne_zero vn en), dl, d4]
  have nlow (c : F[X]) (hc : c.natDegree = 0) : (c * N * E ^ 2).natDegree ≤ 2 * E.natDegree + 32 :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have lnlow (c : F[X]) (hc : c.natDegree = 0) : (c * L * N * E ^ 2).natDegree ≤ 2 * E.natDegree + 160 := by
    have h1 : (c * L).natDegree ≤ 128 := natDegree_mul_le.trans (by omega)
    have h2 : (c * L * N).natDegree ≤ 160 := natDegree_mul_le.trans (by omega)
    exact natDegree_mul_le.trans (by rw [d0]; omega)
  have d6 : (T * (V * E) + b * N * E ^ 2).natDegree = 64 + v := by
    have h : (T * (V * E)).natDegree = 64 + v := by rw [natDegree_mul tn (mul_ne_zero vn en), dt, d4]
    have := nlow b db
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d7 : (L * T * (V * E) + a * N * E ^ 2 + b * L * N * E ^ 2).natDegree = 192 + v := by
    have h : (L * T * (V * E)).natDegree = 192 + v := by
      rw [natDegree_mul (mul_ne_zero ln tn) (mul_ne_zero vn en), natDegree_mul ln tn, dl, dt, d4]
    have h1 := nlow a da
    have h2 := lnlow b db
    have h3 : (L * T * (V * E) + a * N * E ^ 2).natDegree = 192 + v :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h3
  have d9 : (L * W).natDegree = 128 + w := by rw [natDegree_mul ln wn, dl, dw]
  have d10 : (T * W + G * N * E ^ 2).natDegree = 64 + w := by
    have h : (T * W).natDegree = 64 + w := by rw [natDegree_mul tn wn, dt, dw]
    have := nlow G dG
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d11 : (L * T * W + D * N * E ^ 2 + G * L * N * E ^ 2).natDegree = 192 + w := by
    have h : (L * T * W).natDegree = 192 + w := by
      rw [natDegree_mul (mul_ne_zero ln tn) wn, natDegree_mul ln tn, dl, dt, dw]
    have h1 := nlow D dD
    have h2 := lnlow G dG
    have h3 : (L * T * W + D * N * E ^ 2).natDegree = 192 + w :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h3
  let P : Fin 12 → F[X] := ![E ^ 2, L * E ^ 2, T * E ^ 2, L * T * E ^ 2,
    V * E, L * (V * E), T * (V * E) + b * N * E ^ 2,
    L * T * (V * E) + a * N * E ^ 2 + b * L * N * E ^ 2,
    W, L * W, T * W + G * N * E ^ 2, L * T * W + D * N * E ^ 2 + G * L * N * E ^ 2]
  have nn : ∀ j : Fin 12, P j ≠ 0 := by
    intro j; fin_cases j
    · exact e2
    · exact mul_ne_zero ln e2
    · exact mul_ne_zero tn e2
    · exact mul_ne_zero (mul_ne_zero ln tn) e2
    · exact mul_ne_zero vn en
    · exact mul_ne_zero ln (mul_ne_zero vn en)
    · exact ndne62 d6 (by omega)
    · exact ndne62 d7 (by omega)
    · exact wn
    · exact mul_ne_zero ln wn
    · exact ndne62 d10 (by omega)
    · exact ndne62 d11 (by omega)
  have degs : (fun j : Fin 12 => (P j).natDegree % 256) =
      (fun j : Fin 12 => ![2 * E.natDegree, 2 * E.natDegree + 128, 2 * E.natDegree + 64,
        2 * E.natDegree + 192, v, 128 + v, 64 + v, 192 + v,
        w, 128 + w, 64 + w, 192 + w] j % 256) := by
    funext j; fin_cases j <;> simp [P, d0, d1, d2, d3, d4, d5, d6, d7, dw, d9, d10, d11]
  refine uAz8_12 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 P nn ?_ eq
  rw [degs]
  exact uBky34 (2 * E.natDegree) v w vp vl wp wl nw ne lt nl nv nu

private theorem tri62_34 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 128) (dt : T.natDegree = 64)
    (dv : V.natDegree + E.natDegree = v) (dw : W.natDegree = w)
    (dn : N.natDegree ≤ 32) (vn : V ≠ 0) (wn : W ≠ 0)
    (vp : 2 * E.natDegree < v + 32) (vl : v < 2 * E.natDegree + 64)
    (wp : 2 * E.natDegree < w + 32) (wl : w < 2 * E.natDegree + 128)
    (nw : w ≠ 2 * E.natDegree + 64) (ne : w ≠ v) (lt : w < v + 64) (nl : v < w + 64)
    (nv : v ≠ 2 * E.natDegree) (nu : w ≠ 2 * E.natDegree)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dd : d.natDegree = 0) (dg : g.natDegree = 0)
    (dh : h.natDegree = 0)
    (pa : udn a) (pb : udn b) (pj : udn j) (pk : udn k) (pm : udn m)
    (pn : udn n) (pc : udn c) (pd : udn d) (pg : udn g) (ph : udn h)
    (pu : udn u) (pt : udn t)
    (ll : L ^ 2 = T + j * L + k) (tt : T ^ 2 = N + m * T + n * L + t)
    (rv : R = V + (a * L + b * T + c) * E)
    (rw0 : R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)
    {x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : F[X]}
    (p0 : udn x0) (p1 : udn x1) (p2 : udn x2) (p3 : udn x3)
    (p4 : udn y0) (p5 : udn y1) (p6 : udn y2) (p7 : udn y3)
    (p8 : udn z0) (p9 : udn z1) (p10 : udn z2) (p11 : udn z3)
    (eq : (x0 + x1 * L + x2 * T + x3 * L * T) * E ^ 2 +
          (y0 + y1 * L + y2 * T + y3 * L * T) * R * E +
          (z0 + z1 * L + z2 * T + z3 * L * T) * R ^ 2 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧
    z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0 := by
  have dD : (d - a * h).natDegree = 0 := Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG : (g - b * h).natDegree = 0 := Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  let B0 := a * y0 + d * z0; let C0 := b * y0 + g * z0
  let B1 := a * y1 + d * z1; let C1 := b * y1 + g * z1
  let B2 := a * y2 + d * z2; let C2 := b * y2 + g * z2
  let B3 := a * y3 + d * z3; let C3 := b * y3 + g * z3
  have pB0 : udn B0 := (pa.mul p4).add (pd.mul p8)
  have pC0 : udn C0 := (pb.mul p4).add (pg.mul p8)
  have pB1 : udn B1 := (pa.mul p5).add (pd.mul p9)
  have pC1 : udn C1 := (pb.mul p5).add (pg.mul p9)
  have pB2 : udn B2 := (pa.mul p6).add (pd.mul p10)
  have pC2 : udn C2 := (pb.mul p6).add (pg.mul p10)
  have pB3 : udn B3 := (pa.mul p7).add (pd.mul p11)
  have pC3 : udn C3 := (pb.mul p7).add (pg.mul p11)
  have A0 : udn (x0 + c * y0 + u * z0 + B1 * k + C2 * t + B3 * t + C3 * (n * k)) :=
    (((((p0.add (pc.mul p4)).add (pu.mul p8)).add (pB1.mul pk)).add (pC2.mul pt)).add (pB3.mul pt)).add (pC3.mul (pn.mul pk))
  have A1 : udn (x1 + c * y1 + u * z1 + B0 + B1 * j + C2 * n + B3 * n + C3 * (n * j + t)) :=
    ((((((p1.add (pc.mul p5)).add (pu.mul p9)).add pB0).add (pB1.mul pj)).add (pC2.mul pn)).add (pB3.mul pn)).add (pC3.mul ((pn.mul pj).add pt))
  have A2 : udn (x2 + c * y2 + u * z2 + C0 + B1 + C2 * m + B3 * (m + k) + C3 * n) :=
    ((((((p2.add (pc.mul p6)).add (pu.mul p10)).add pC0).add pB1).add (pC2.mul pm)).add (pB3.mul (pm.add pk))).add (pC3.mul pn)
  have A3 : udn (x3 + c * y3 + u * z3 + C1 + B2 + B3 * j + C3 * m) :=
    (((((p3.add (pc.mul p7)).add (pu.mul p11)).add pC1).add pB2).add (pB3.mul pj)).add (pC3.mul pm)
  have q := grid62_34 en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu da db dD dG
    A0 A1 A2 A3 (p4.add (ph.mul p8)) (p5.add (ph.mul p9)) (p6.add (ph.mul p10)) (p7.add (ph.mul p11))
    p8 p9 p10 p11 (by
      rw [rw0, rv] at eq
      unfold B0 C0 B1 C1 B2 C2 B3 C3
      linear_combination eq - (B1 + C3 * n + B3 * T) * E ^ 2 * ll - (C2 + B3 + C3 * L) * E ^ 2 * tt)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, rfl, rfl, rfl, rfl⟩ := q
  simp only [mul_zero, add_zero] at r4 r5 r6 r7
  simp only [B0, C0, B1, C1, B2, C2, B3, C3, r4, r5, r6, r7, mul_zero, zero_mul, add_zero] at r0 r1 r2 r3
  exact ⟨r0, r1, r2, r3, r4, r5, r6, r7, rfl, rfl, rfl, rfl⟩

theorem uBAw34 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 128) (dt : T.natDegree = 64)
    (dv : V.natDegree + E.natDegree = v) (dw : W.natDegree = w)
    (dn : N.natDegree ≤ 32) (vn : V ≠ 0) (wn : W ≠ 0)
    (vp : 2 * E.natDegree < v + 32) (vl : v < 2 * E.natDegree + 64)
    (wp : 2 * E.natDegree < w + 32) (wl : w < 2 * E.natDegree + 128)
    (nw : w ≠ 2 * E.natDegree + 64) (ne : w ≠ v) (lt : w < v + 64) (nl : v < w + 64)
    (nv : v ≠ 2 * E.natDegree) (nu : w ≠ 2 * E.natDegree)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dd : d.natDegree = 0) (dg : g.natDegree = 0)
    (dh : h.natDegree = 0)
    (pa : udn a) (pb : udn b) (pj : udn j) (pk : udn k) (pm : udn m)
    (pn : udn n) (pc : udn c) (pd : udn d) (pg : udn g) (ph : udn h)
    (pu : udn u) (pt : udn t)
    (ll : L ^ 2 = T + j * L + k) (tt : T ^ 2 = N + m * T + n * L + t)
    (rv : R = V + (a * L + b * T + c) * E)
    (rw0 : R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)
    (x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 : F[X])
    (rel : x0 ^ 256 * E ^ 2 + y0 ^ 256 * R * E + z0 ^ 256 * R ^ 2 +
           x1 ^ 256 * L * E ^ 2 + y1 ^ 256 * L * R * E + z1 ^ 256 * L * R ^ 2 +
           x2 ^ 256 * L ^ 2 * E ^ 2 + y2 ^ 256 * L ^ 2 * R * E + z2 ^ 256 * L ^ 2 * R ^ 2 +
           x3 ^ 256 * L ^ 3 * E ^ 2 + y3 ^ 256 * L ^ 3 * R * E + z3 ^ 256 * L ^ 3 * R ^ 2 = 0) :
    x0 = 0 ∧ y0 = 0 ∧ z0 = 0 ∧ x1 = 0 ∧ y1 = 0 ∧ z1 = 0 ∧
    x2 = 0 ∧ y2 = 0 ∧ z2 = 0 ∧ x3 = 0 ∧ y3 = 0 ∧ z3 = 0 := by
  have pw := udn.pow (F := F)
  have l3 : L ^ 3 = L * T + j * T + (j * j + k) * L + j * k := by
    linear_combination (L + j) * ll
  have pjjk : udn (j * j + k) := (pj.mul pj).add pk
  have pjk : udn (j * k) := pj.mul pk
  have q := tri62_34 en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    (((pw x0).add (pk.mul (pw x2))).add (pjk.mul (pw x3)))
    (((pw x1).add (pj.mul (pw x2))).add (pjjk.mul (pw x3)))
    ((pw x2).add (pj.mul (pw x3))) (pw x3)
    (((pw y0).add (pk.mul (pw y2))).add (pjk.mul (pw y3)))
    (((pw y1).add (pj.mul (pw y2))).add (pjjk.mul (pw y3)))
    ((pw y2).add (pj.mul (pw y3))) (pw y3)
    (((pw z0).add (pk.mul (pw z2))).add (pjk.mul (pw z3)))
    (((pw z1).add (pj.mul (pw z2))).add (pjjk.mul (pw z3)))
    ((pw z2).add (pj.mul (pw z3))) (pw z3) (by
      rw [l3, ll] at rel
      linear_combination rel)
  obtain ⟨hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3, hz0, hz1, hz2, hz3⟩ := q
  simp only [hx3, hy3, hz3, mul_zero, add_zero] at hx2 hy2 hz2 hx1 hy1 hz1 hx0 hy0 hz0
  simp only [hx2, hy2, hz2, mul_zero, add_zero] at hx1 hy1 hz1 hx0 hy0 hz0
  exact ⟨eq_zero_of_pow_eq_zero hx0, eq_zero_of_pow_eq_zero hy0, eq_zero_of_pow_eq_zero hz0,
    eq_zero_of_pow_eq_zero hx1, eq_zero_of_pow_eq_zero hy1, eq_zero_of_pow_eq_zero hz1,
    eq_zero_of_pow_eq_zero hx2, eq_zero_of_pow_eq_zero hy2, eq_zero_of_pow_eq_zero hz2,
    eq_zero_of_pow_eq_zero hx3, eq_zero_of_pow_eq_zero hy3, eq_zero_of_pow_eq_zero hz3⟩

theorem uAz7_76_34 [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0)
    (hi : p.natDegree < e.natDegree + 64)
    (bad8 : p.natDegree ≠ e.natDegree + 8) (bad16 : p.natDegree ≠ e.natDegree + 16)
    (bad32 : p.natDegree ≠ e.natDegree + 32)
    (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 : F[X])
    (rel : let L := linear η low6; let r := e * linear η high6 + p
      a0 ^ 256 * e ^ 2 + b0 ^ 256 * r * e + c0 ^ 256 * r ^ 2 +
      a1 ^ 256 * L * e ^ 2 + b1 ^ 256 * L * r * e + c1 ^ 256 * L * r ^ 2 +
      a2 ^ 256 * L ^ 2 * e ^ 2 + b2 ^ 256 * L ^ 2 * r * e + c2 ^ 256 * L ^ 2 * r ^ 2 +
      a3 ^ 256 * L ^ 3 * e ^ 2 + b3 ^ 256 * L ^ 3 * r * e + c3 ^ 256 * L ^ 3 * r ^ 2 = 0) :
    a0 = 0 ∧ b0 = 0 ∧ c0 = 0 ∧ a1 = 0 ∧ b1 = 0 ∧ c1 = 0 ∧
    a2 = 0 ∧ b2 = 0 ∧ c2 = 0 ∧ a3 = 0 ∧ b3 = 0 ∧ c3 = 0 := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss⟩ := uBhp η
  let L := linear η low6; let R := e * linear η high6 + p
  have dl : L.natDegree = 128 := udv η low6 7 ujt.1 ujt.2
  let V := e * V₀ + p; let W := e ^ 2 * W₀ + p ^ 2 - h * p * e
  let v := max 32 (p.natDegree - e.natDegree)
  let w := max 16 (2 * p.natDegree - 2 * e.natDegree)
  have dv : V.natDegree = e.natDegree + v := by
    have j := natDegree_mul en (ndne62 dv0 (by decide))
    unfold V v
    by_cases a : p.natDegree < e.natDegree + 32
    · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
    · rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]; omega
  have dw : W.natDegree = 2 * e.natDegree + w := by
    have j := natDegree_mul (pow_ne_zero 2 en) (ndne62 dw0 (by decide))
    rw [natDegree_pow] at j
    have d0 := natDegree_pow p 2
    have low := (natDegree_mul_le (p := h * p) (q := e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x : (e ^ 2 * W₀ + p ^ 2).natDegree = 2 * e.natDegree + w := by
      unfold w
      by_cases a : p.natDegree < e.natDegree + 8
      · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
      · rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]; omega
    unfold W; unfold w at *
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]; omega
  have vn := ndne62 dv (by unfold v; omega)
  have wn := ndne62 dw (by unfold w; omega)
  have rv : R = V + (a * L + b * T + c) * e := by unfold R V L; rw [rr]; ring
  have rw0 : R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2 := by
    unfold R W V L; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  exact uBAw34 en dl dt (V := V) (W := W) (v := 2 * e.natDegree + v) (w := 2 * e.natDegree + w)
    (by omega) dw dn vn wn
    (by unfold v; omega) (by unfold v; omega) (by unfold w; omega) (by unfold w; omega)
    (by unfold w; omega) (by unfold v w; omega) (by unfold v w; omega) (by unfold v w; omega)
    (by unfold v; omega) (by unfold w; omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 rel

end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Grid

section UnitNarrow62Eight
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section

theorem uAry (p : F[X]) (n : ℕ) :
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

private def uAVr {K : Type} [Field K] (h w₀ w₁ w₂ w₃ w₄ : K) :=
 (((w₀^2+h^2*w₁)^2+h^6*w₂)^2+h^14*w₃)^2+h^30*w₄

private theorem uBUc :
 uAVr coh62 (atIndex coW62 0) (atIndex coW62 1) (atIndex coW62 2)
  (atIndex coW62 3) (atIndex coW62 4) ≠ 0 := by decide +kernel

private theorem uD0y (h x₀ x₁ x₂ x₃ : F) :
 uAVr h (h*x₀) (x₀^2+h*x₁) (x₁^2+h*x₂) (x₂^2+h*x₃) (x₃^2)=0 := by
 unfold uAVr
 have h1 : (h*x₀)^2+h^2*(x₀^2+h*x₁)=h^3*x₁ := by
  rw [mul_pow,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h2 : (h^3*x₁)^2+h^6*(x₁^2+h*x₂)=h^7*x₂ := by
  rw [mul_pow,←pow_mul,show 3*2=6 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h3 : (h^7*x₂)^2+h^14*(x₂^2+h*x₃)=h^15*x₃ := by
  rw [mul_pow,←pow_mul,show 7*2=14 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,mul_pow,←pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]

private theorem uCb4 (η : BF64 →+* F) (A : F[X]) (da : A.natDegree≤8) :
 0 < (linear η coW62+A^2-C (η coh62)*A).natDegree := by
 by_contra! lo
 have step (n : ℕ) : η (atIndex coW62 n) = (A^2).coeff (2^n) + η coh62*A.coeff (2^n) := by
  have hi := coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0 < 2^n by positivity))
  rw [coeff_sub,coeff_add,uek,coeff_C_mul] at hi
  have t := eq_sub_of_add_eq (sub_eq_zero.mp hi)
  rw [t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
 have no := (map_ne_zero η).mpr uBUc
 simp only [uAVr,map_add,map_mul,map_pow,step,uAry] at no
 apply no
 norm_num [coeff_eq_zero_of_natDegree_lt (da.trans_lt (show 8<16 by decide))]
 exact uD0y _ _ _ _ _

theorem uBCZ (A B e p : F[X]) (d:ℕ)
 (de : e≠0) (dp : p.natDegree≤e.natDegree+d) (hB:B.natDegree≤e.natDegree)
 (eq : B+e*A=p) : A.natDegree≤d := by
 by_cases an:A=0
 ·simp [an]
 have t : e*A = p-B := eq_sub_of_add_eq' eq
 have h := natDegree_sub_le p B
 rw [←t,natDegree_mul de an] at h
 omega

theorem uASy (e p : F[X]) (he : 0<e.natDegree) :
 ∃ A B : F[X],B.natDegree < e.natDegree ∧ B+e*A=p := by
 exact ⟨p/e,p%e,natDegree_mod_lt p (by omega),EuclideanDomain.mod_add_div _ _⟩

private theorem uBko (η : BF64 →+* F) {e p:F[X]} (he : 0<e.natDegree)
 (dp : p.natDegree ≤ e.natDegree+8) :
 2*e.natDegree < (e^2*linear η coW62+p^2-C (η coh62)*p*e).natDegree := by
 obtain ⟨A,B,bl,ef⟩ := uASy e p he
 have en : e≠0 := by intro z;rw [z,natDegree_zero] at he;omega
 have da := uBCZ A B e p _ en dp bl.le ef
 have o := uCb4 η A da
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

theorem uAuI [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (_cop:IsCoprime p e)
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
    ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=uASq η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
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
    exact uBko η (by omega) gap.le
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
  exact uBAX en dl dt dv dw dn (by decide) (by decide)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel


theorem uAuI75 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (_cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (gap : p.natDegree=e.natDegree+8)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂:F[X])
    (rel:let L:=linear η low6;let r:=e*linear η high6+p
         a₀^256*e^2+b₀^256*r*e+c₀^256*r^2+
         a₁^256*L*e^2+b₁^256*L*r*e+c₁^256*L*r^2+
         a₂^256*L^2*e^2+b₂^256*L^2*r*e+c₂^256*L^2*r^2=0):
    a₀=0∧b₀=0∧c₀=0∧a₁=0∧b₁=0∧c₁=0∧a₂=0∧b₂=0∧c₂=0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=uASq η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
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
    exact uBko η (by omega) gap.le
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
  exact uBAX en dl dt dv dw dn (by decide) (by decide)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel


theorem uAuI76_34 [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0)
    (he : 0 < e.natDegree) (gap : p.natDegree = e.natDegree + 8)
    (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 : F[X])
    (rel : let L := linear η low6; let r := e * linear η high6 + p
      a0 ^ 256 * e ^ 2 + b0 ^ 256 * r * e + c0 ^ 256 * r ^ 2 +
      a1 ^ 256 * L * e ^ 2 + b1 ^ 256 * L * r * e + c1 ^ 256 * L * r ^ 2 +
      a2 ^ 256 * L ^ 2 * e ^ 2 + b2 ^ 256 * L ^ 2 * r * e + c2 ^ 256 * L ^ 2 * r ^ 2 +
      a3 ^ 256 * L ^ 3 * e ^ 2 + b3 ^ 256 * L ^ 3 * r * e + c3 ^ 256 * L ^ 3 * r ^ 2 = 0) :
    a0 = 0 ∧ b0 = 0 ∧ c0 = 0 ∧ a1 = 0 ∧ b1 = 0 ∧ c1 = 0 ∧
    a2 = 0 ∧ b2 = 0 ∧ c2 = 0 ∧ a3 = 0 ∧ b3 = 0 ∧ c3 = 0 := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, _, _, w₀, _, _, _, _, _, _, _, _, _, _, h₀, _⟩ := uASq η
  let L := linear η low6; let R := e * linear η high6 + p
  have dl : L.natDegree = 128 := udv η low6 7 ujt.1 ujt.2
  let V := e * V₀ + p; let W := e ^ 2 * W₀ + p ^ 2 - h * p * e
  have nz : V₀ ≠ 0 := by intro z; rw [z, natDegree_zero] at dv0; omega
  have dv : V.natDegree = e.natDegree + 32 := by
    have k := natDegree_mul en nz; unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
  have low : 2 * e.natDegree < W.natDegree := by
    unfold W; rw [w₀, h₀]; exact uBko η he gap.le
  have high : W.natDegree ≤ 2 * e.natDegree + 16 := by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_pow]; omega)) (by rw [natDegree_pow]; omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have vn : V ≠ 0 := by intro z; rw [z, natDegree_zero] at dv; omega
  have wn : W ≠ 0 := by intro z; rw [z, natDegree_zero] at low; omega
  have rv : R = V + (a * L + b * T + c) * e := by unfold R V L; rw [rr]; ring
  have rw0 : R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2 := by
    unfold R W V L; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  exact uBAw34 en dl dt (V := V) (W := W) (v := 2 * e.natDegree + 32) (w := W.natDegree)
    (by omega) rfl dn vn wn
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 rel


private theorem uBko0 (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0) (de : e.natDegree = 0)
    (dp : p.natDegree ≤ 8) :
    0 < (e ^ 2 * linear η coW62 + p ^ 2 - C (η coh62) * p * e).natDegree := by
  set c : F := e.coeff 0
  have he : e = C c := eq_C_of_natDegree_eq_zero de
  have hc : c ≠ 0 := by
    intro z; apply en; rw [he, z, map_zero]
  let A : F[X] := C c⁻¹ * p
  have ef : e * A = p := by
    dsimp only [A]; rw [he, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have da : A.natDegree ≤ 8 := (natDegree_C_mul_le _ _).trans dp
  have o := uCb4 η A da
  have nz : linear η coW62 + A ^ 2 - C (η coh62) * A ≠ 0 := by
    intro z; rw [z, natDegree_zero] at o; omega
  have h := natDegree_mul (pow_ne_zero 2 en) nz
  have eq : e ^ 2 * linear η coW62 + p ^ 2 - C (η coh62) * p * e =
      e ^ 2 * (linear η coW62 + A ^ 2 - C (η coh62) * A) := by
    rw [← ef]; ring
  rw [eq, h]; omega

theorem uAuI76_34_z0 [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0)
    (de : e.natDegree = 0) (gap : p.natDegree = 8)
    (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 : F[X])
    (rel : let L := linear η low6; let r := e * linear η high6 + p
      a0 ^ 256 * e ^ 2 + b0 ^ 256 * r * e + c0 ^ 256 * r ^ 2 +
      a1 ^ 256 * L * e ^ 2 + b1 ^ 256 * L * r * e + c1 ^ 256 * L * r ^ 2 +
      a2 ^ 256 * L ^ 2 * e ^ 2 + b2 ^ 256 * L ^ 2 * r * e + c2 ^ 256 * L ^ 2 * r ^ 2 +
      a3 ^ 256 * L ^ 3 * e ^ 2 + b3 ^ 256 * L ^ 3 * r * e + c3 ^ 256 * L ^ 3 * r ^ 2 = 0) :
    a0 = 0 ∧ b0 = 0 ∧ c0 = 0 ∧ a1 = 0 ∧ b1 = 0 ∧ c1 = 0 ∧
    a2 = 0 ∧ b2 = 0 ∧ c2 = 0 ∧ a3 = 0 ∧ b3 = 0 ∧ c3 = 0 := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, _, _, w₀, _, _, _, _, _, _, _, _, _, _, h₀, _⟩ := uASq η
  let L := linear η low6; let R := e * linear η high6 + p
  have dl : L.natDegree = 128 := udv η low6 7 ujt.1 ujt.2
  let V := e * V₀ + p; let W := e ^ 2 * W₀ + p ^ 2 - h * p * e
  have nz : V₀ ≠ 0 := by intro z; rw [z, natDegree_zero] at dv0; omega
  have dv : V.natDegree = 32 := by
    have k := natDegree_mul en nz; unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
  have low : 0 < W.natDegree := by
    unfold W; rw [w₀, h₀]; exact uBko0 η en de gap.le
  have high : W.natDegree ≤ 16 := by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_pow]; omega)) (by rw [natDegree_pow]; omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have vn : V ≠ 0 := by intro z; rw [z, natDegree_zero] at dv; omega
  have wn : W ≠ 0 := by intro z; rw [z, natDegree_zero] at low; omega
  have rv : R = V + (a * L + b * T + c) * e := by unfold R V L; rw [rr]; ring
  have rw0 : R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2 := by
    unfold R W V L; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  exact uBAw34 en dl dt (V := V) (W := W) (v := 32) (w := W.natDegree)
    (by omega) rfl dn vn wn
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 rel

end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Eight


section UnitNarrow32Joint
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section

def coT32 : List BF64 := [elt 1303618024835544134, elt 5684479608514716914, elt 14794250692487772167, elt 3932708424563777137, elt 14419344604273111850, elt 17767548665829407787]
def coV32 : List BF64 := [elt 14608929239452998791, elt 11816834735794750373, elt 26768567744636499, elt 14867416058248082883, elt 4864107176016921103]
def coW32 : List BF64 := [elt 7766846860330507597, elt 13936145131238072881, elt 15579076690186077993, elt 8395405377498867834]
def coN32 : List BF64 := [elt 15280965353600664308, elt 16603442231987070788, elt 1915903065863907817, elt 12016253143573823205, elt 7214403359884645075]
def coa32 : BF64 := elt 12569172795180910173
def cob32 : BF64 := elt 11811154227172110532
def coj32 : BF64 := elt 7912219416426136313
def cok32 : List BF64 := [elt 18433010755362860723]
def com32 : BF64 := elt 13754472596262200021
def con32 : BF64 := elt 1387671194695260064
def coc32 : List BF64 := [elt 5350820038331330747, elt 8613978429838502255, elt 14261670969345297925, elt 12254737762656960975, elt 10182419844843396460, elt 17961042017278059423, elt 17727181491632236913, elt 1]
def cod32 : BF64 := elt 7572150027690956926
def cog32 : BF64 := elt 14847642483420755496
def coh32 : BF64 := elt 8250708895999700540
def cou32 : List BF64 := [elt 3192246520781038585, elt 17864900152441799813, elt 14091994952967955538, elt 6987629168795609943, elt 12373743710590356244, elt 15221013431744596438, elt 4674724511101453951, elt 6308770283568019696, elt 1]
def cor032 : BF64 := elt 9317277711172954353
def cor132 : BF64 := elt 1014553175250223455
def coR032 : List BF64 := [elt 14714214906279710186, elt 4724853406371499650, elt 4352456575774891901, elt 16806738586440887878, elt 13354448639265047883]
def coWR32 : List BF64 := [elt 8411255325102345257, elt 3388987981239511474, elt 12972780144255618525, elt 6619006039618417618]
def cord32 : BF64 := elt 16160149930810731262
def corg32 : BF64 := elt 10151654092731221564
def corh32 : BF64 := elt 2073763880975900195
def coru32 : List BF64 := [elt 1601722681089154974, elt 1]

private theorem rowT32 : sq low5 =
    plus (plus coT32 (scale coj32 low5)) (shift 7 cok32) := by decide +kernel
private theorem rowN32 : sq coT32 =
    plus (plus coN32 (scale com32 coT32)) (scale con32 low5) := by decide +kernel
private theorem rowV32 : high5 =
    plus (plus (plus coV32 (scale coa32 low5)) (scale cob32 coT32)) (shift 7 coc32) := by decide +kernel
private theorem rowW32 : sq high5 =
    plus (plus (plus (plus coW32 (scale coh32 coV32)) (scale cod32 low5))
      (scale cog32 coT32)) (shift 7 cou32) := by decide +kernel
private theorem rowTop32 : coc32 =
    plus (plus (plus coR032 (scale cor032 low5)) (scale cor132 coT32)) (shift 7 [1]) := by decide +kernel
private theorem rowR232 : sq coc32 =
    plus (plus (plus (plus coWR32 (scale corh32 coV32)) (scale cord32 low5))
      (scale corg32 coT32)) (shift 7 coru32) := by decide +kernel

variable {F : Type} [Field F] [CharP F 2]

def udn128 (a : F[X]) := ∃ z : F[X], a = z ^ 128

private theorem udn128.add {a b : F[X]} (u : udn128 a) (v : udn128 b) : udn128 (a + b) := by
  obtain ⟨x, rfl⟩ := u; obtain ⟨y, rfl⟩ := v
  exact ⟨x + y, by rw [show (128 : ℕ) = 2 ^ 7 by decide, add_pow_char_pow _ _ 2]⟩

private theorem udn128.sub {a b : F[X]} (u : udn128 a) (v : udn128 b) : udn128 (a - b) := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]; exact u.add v

private theorem udn128.mul {a b : F[X]} (u : udn128 a) (v : udn128 b) : udn128 (a * b) := by
  obtain ⟨x, rfl⟩ := u; obtain ⟨y, rfl⟩ := v
  exact ⟨x * y, by rw [mul_pow]⟩

private theorem udn128.pow (a : F[X]) : udn128 (a ^ 128) := ⟨a, rfl⟩

private theorem u34_128 [IsAlgClosed F] (z : F) : udn128 (C z) := by
  obtain ⟨q, e⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 128) (by decide)
  exact ⟨C q, by rw [← map_pow, e]⟩

private theorem u6g_128 [IsAlgClosed F] {a : F[X]} (d : a.natDegree = 0) : udn128 a := by
  rw [eq_C_of_natDegree_eq_zero d]; exact u34_128 _

theorem uCOC_128 {ι : Type} [Fintype ι] (w P : ι → F[X])
    (nn : ∀ j, P j ≠ 0)
    (sep : Function.Injective (fun j => (P j).natDegree % 128))
    (eq : (∑ j, (w j) ^ 128 * P j) = 0) : ∀ j, w j = 0 := by
  classical
  intro k; by_contra n
  have ne : (Finset.univ.filter (fun i => w i ≠ 0)).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, n⟩⟩
  let deg := fun i => ((w i) ^ 128 * P i).natDegree
  have md (i : ι) (h : w i ≠ 0) : deg i % 128 = (P i).natDegree % 128 := by
    unfold deg; rw [natDegree_mul (pow_ne_zero _ h) (nn i), natDegree_pow]; omega
  obtain ⟨i, hi, top⟩ := Finset.exists_max_image _ deg ne
  have wi := (Finset.mem_filter.mp hi).2
  have e := congrArg (fun f : F[X] => f.coeff (deg i)) eq
  rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single i] at e
  · exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 128 wi) (nn i))) e
  · intro j _ hji
    by_cases wj : w j = 0
    · simp [wj]
    apply coeff_eq_zero_of_natDegree_lt
    have le := top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, wj⟩)
    apply lt_of_le_of_ne le
    intro same
    exact hji (sep (by dsimp only; rw [← md j wj, ← md i wi, same]))
  · simp

theorem indep9_128 (a b c d e f g h i A B C D E G H J K : F[X])
    (nn : A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧ E ≠ 0 ∧ G ≠ 0 ∧ H ≠ 0 ∧ J ≠ 0 ∧ K ≠ 0)
    (sep : Function.Injective (fun j : Fin 9 =>
      ![A.natDegree, B.natDegree, C.natDegree, D.natDegree, E.natDegree, G.natDegree,
        H.natDegree, J.natDegree, K.natDegree] j % 128))
    (eq : a ^ 128 * A + b ^ 128 * B + c ^ 128 * C + d ^ 128 * D + e ^ 128 * E +
      f ^ 128 * G + g ^ 128 * H + h ^ 128 * J + i ^ 128 * K = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0 := by
  let P : Fin 9 → F[X] := ![A, B, C, D, E, G, H, J, K]
  let w : Fin 9 → F[X] := ![a, b, c, d, e, f, g, h, i]
  have nonzero : ∀ j, P j ≠ 0 := by simp [P, Fin.forall_fin_succ]; exact nn
  have distinct : Function.Injective (fun j => (P j).natDegree % 128) := by
    have ident : (fun j => (P j).natDegree % 128) =
        (fun j : Fin 9 => ![A.natDegree, B.natDegree, C.natDegree, D.natDegree, E.natDegree,
          G.natDegree, H.natDegree, J.natDegree, K.natDegree] j % 128) := by
      funext j; fin_cases j <;> rfl
    rw [ident]; exact sep
  have total : (∑ j, (w j) ^ 128 * P j) = 0 := by
    simpa [Fin.sum_univ_succ, w, P, add_assoc] using eq
  have h0 := uCOC_128 w P nonzero distinct total
  exact ⟨h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 8⟩

private theorem uAz8_128 {a b c d e f g h i : F[X]}
    (pa : udn128 a) (pb : udn128 b) (pc : udn128 c) (pd : udn128 d) (pe : udn128 e)
    (pf : udn128 f) (pg : udn128 g) (ph : udn128 h) (pi : udn128 i)
    (A B C D E G H J K : F[X])
    (nn : A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧ E ≠ 0 ∧ G ≠ 0 ∧ H ≠ 0 ∧ J ≠ 0 ∧ K ≠ 0)
    (sep : Function.Injective (fun j : Fin 9 =>
      ![A.natDegree, B.natDegree, C.natDegree, D.natDegree, E.natDegree, G.natDegree,
        H.natDegree, J.natDegree, K.natDegree] j % 128))
    (eq : a * A + b * B + c * C + d * D + e * E + f * G + g * H + h * J + i * K = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0 := by
  obtain ⟨a, rfl⟩ := pa; obtain ⟨b, rfl⟩ := pb; obtain ⟨c, rfl⟩ := pc
  obtain ⟨d, rfl⟩ := pd; obtain ⟨e, rfl⟩ := pe; obtain ⟨f, rfl⟩ := pf
  obtain ⟨g, rfl⟩ := pg; obtain ⟨h, rfl⟩ := ph; obtain ⟨i, rfl⟩ := pi
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    indep9_128 a b c d e f g h i A B C D E G H J K nn sep eq
  simp

private theorem ndne32 {p : F[X]} {n : ℕ} (eq : p.natDegree = n) (h : 0 < n) : p ≠ 0 := by
  intro z; rw [z, natDegree_zero] at eq; omega

theorem uASq_128 [IsAlgClosed F] (η : BF64 →+* F) :
    let L := linear η low5
    let R := linear η high5
    ∃ T V W N a b j k m n c d g h u t : F[X],
    T.natDegree = 32 ∧ V.natDegree = 16 ∧ W.natDegree = 8 ∧ N.natDegree ≤ 16 ∧
    a ≠ 0 ∧ b ≠ 0 ∧ (d - a * h) ≠ 0 ∧ a.natDegree = 0 ∧ b.natDegree = 0 ∧ d.natDegree = 0 ∧
    g.natDegree = 0 ∧ h.natDegree = 0 ∧ udn128 a ∧ udn128 b ∧
    udn128 j ∧ udn128 k ∧ udn128 m ∧ udn128 n ∧
    udn128 c ∧ udn128 d ∧ udn128 g ∧ udn128 h ∧
    udn128 u ∧ udn128 t ∧
    L ^ 2 = T + j * L + k ∧ T ^ 2 = N + m * T + n * L + t ∧
    R = V + a * L + b * T + c ∧ R ^ 2 = W + h * V + d * L + g * T + u ∧
    T = linear η coT32 ∧ V = linear η coV32 ∧ W = linear η coW32 ∧ N = linear η coN32 ∧
    a = C (η coa32) ∧ b = C (η cob32) ∧ j = C (η coj32) ∧ k = (linear η cok32) ^ 128 ∧
    m = C (η com32) ∧ n = C (η con32) ∧ c = (linear η coc32) ^ 128 ∧ d = C (η cod32) ∧
    g = C (η cog32) ∧ h = C (η coh32) ∧ u = (linear η cou32) ^ 128 ∧ t = 0 := by
  let σ : BF64 →+* F[X] := C.comp η
  have nz {c : BF64} (n : c ≠ 0) : σ c ≠ 0 := C_ne_zero.mpr ((map_ne_zero η).mpr n)
  refine ⟨linear η coT32, linear η coV32, linear η coW32, linear η coN32,
    σ coa32, σ cob32, σ coj32, (linear η cok32) ^ 128, σ com32, σ con32,
    (linear η coc32) ^ 128, σ cod32, σ cog32, σ coh32, (linear η cou32) ^ 128, 0,
    udv η coT32 5 (by decide) (by decide +kernel),
    udv η coV32 4 (by decide) (by decide +kernel),
    udv η coW32 3 (by decide) (by decide +kernel),
    ujC η coN32 4 (by decide),
    nz (by decide +kernel), nz (by decide +kernel), ?_,
    natDegree_C _, natDegree_C _, natDegree_C _, natDegree_C _, natDegree_C _,
    u34_128 _, u34_128 _, u34_128 _, ⟨_, rfl⟩, u34_128 _, u34_128 _, ⟨_, rfl⟩,
    u34_128 _, u34_128 _, u34_128 _, ⟨_, rfl⟩, ⟨0, by simp⟩,
    ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [← map_mul, ← map_sub]; exact nz (by decide +kernel)
  · change (ucw.leval σ low5 Polynomial.X) ^ 2 = _
    rw [← ucw.lsq, rowT32, ucw.lplus, ucw.lplus, ucw.lscale, ucw.lshift]; rfl
  · change (ucw.leval σ coT32 Polynomial.X) ^ 2 = _
    rw [← ucw.lsq, rowN32, ucw.lplus, ucw.lplus, ucw.lscale, ucw.lscale, add_zero]; rfl
  · change ucw.leval σ high5 Polynomial.X = _
    rw [rowV32, ucw.lplus, ucw.lplus, ucw.lplus, ucw.lscale, ucw.lscale, ucw.lshift]; rfl
  · change (ucw.leval σ high5 Polynomial.X) ^ 2 = _
    rw [← ucw.lsq, rowW32, ucw.lplus, ucw.lplus, ucw.lplus, ucw.lplus,
      ucw.lscale, ucw.lscale, ucw.lscale, ucw.lshift]; rfl

-- ----------------------------------------------------------------------
-- 1. Halved uBAX_128 (0 < v < 32, 0 < w < 64, w != 32, w != v, w < v+32)
-- ----------------------------------------------------------------------
private theorem uBky_128 (q v w : ℕ) (vp : 0 < v) (vl : v < 32) (wp : 0 < w) (wl : w < 64)
    (nw : w ≠ 32) (ne : w ≠ v) (lt : w < v + 32) :
    Function.Injective (fun j : Fin 9 =>
      ![q, q + 64, q + 32, q + v, q + w, q + 96, q + 64 + v, q + 64 + w, q + 32 + max v w] j % 128) := by
  let P : Fin 9 → ℕ := ![0, 64, 32, v, w, 96, 64 + v, 64 + w, 32 + max v w]
  have pi : Function.Injective P := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [P] <;> omega
  have bd (j : Fin 9) : P j < 128 := by fin_cases j <;> simp [P] <;> omega
  have eq : ![q, q + 64, q + 32, q + v, q + w, q + 96, q + 64 + v, q + 64 + w, q + 32 + max v w] =
      fun j => q + P j := by funext j; fin_cases j <;> simp [P, add_assoc]
  intro i j h; rw [eq] at h
  change (q + P i) % 128 = (q + P j) % 128 at h
  have := bd i; have := bd j; apply pi; omega

private def help32 (T V N E b : F[X]) := T * (V * E) + b * N * E ^ 2

private theorem grid32 {E L T V W N a b D G : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dv : V.natDegree = E.natDegree + v) (dw : W.natDegree = 2 * E.natDegree + w)
    (dn : N.natDegree ≤ 16) (vp : 0 < v) (vl : v < 32) (wp : 0 < w) (wl : w < 64)
    (nw : w ≠ 32) (ne : w ≠ v) (lt : w < v + 32)
    (an : a ≠ 0) (bn : b ≠ 0) (Dn : D ≠ 0)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dD : D.natDegree = 0) (dG : G.natDegree = 0)
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : F[X]}
    (p₀ : udn128 x₀) (p₁ : udn128 x₁) (p₂ : udn128 x₂)
    (p₃ : udn128 x₃) (p₄ : udn128 x₄) (p₅ : udn128 x₅)
    (p₆ : udn128 x₆) (p₇ : udn128 x₇) (p₈ : udn128 x₈)
    (eq : x₀ * E ^ 2 + x₁ * (L * E ^ 2) + x₂ * (T * E ^ 2) + x₃ * (V * E) + x₄ * W +
      x₅ * (a * L * T * E ^ 2 + help32 T V N E b) +
      x₆ * (a * L * (V * E) - b * help32 T V N E b) +
      x₇ * (a * L * W - G * help32 T V N E b) +
      x₈ * (a * (T * W + G * N * E ^ 2) - D * help32 T V N E b) = 0) :
    x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 ∧ x₅ = 0 ∧ x₆ = 0 ∧ x₇ = 0 ∧ x₈ = 0 := by
  have ln := ndne32 dl (by decide)
  have tn := ndne32 dt (by decide)
  have vn := ndne32 dv (by omega)
  have wn := ndne32 dw (by omega)
  have e2 := pow_ne_zero 2 en
  let U := help32 T V N E b
  have d0 : (E ^ 2).natDegree = 2 * E.natDegree := natDegree_pow E 2
  have d1 : (L * E ^ 2).natDegree = 2 * E.natDegree + 64 := by rw [natDegree_mul ln e2, d0, dl]; omega
  have d2 : (T * E ^ 2).natDegree = 2 * E.natDegree + 32 := by rw [natDegree_mul tn e2, d0, dt]; omega
  have d3 : (V * E).natDegree = 2 * E.natDegree + v := by rw [natDegree_mul vn en, dv]; omega
  have nlow (c : F[X]) (hc : c.natDegree = 0) : (c * N * E ^ 2).natDegree ≤ 2 * E.natDegree + 16 :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have du : U.natDegree = 2 * E.natDegree + 32 + v := by
    have h : (T * (V * E)).natDegree = 2 * E.natDegree + 32 + v := by
      rw [natDegree_mul tn (mul_ne_zero vn en), dt, d3]; omega
    have := nlow b db; unfold U help32
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have un := ndne32 du (by omega)
  have d5 : (a * L * T * E ^ 2 + U).natDegree = 2 * E.natDegree + 96 := by
    have h : (a * L * T * E ^ 2).natDegree = 2 * E.natDegree + 96 := by
      rw [natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
        natDegree_mul (mul_ne_zero an ln) tn, natDegree_mul an ln, d0, dt, da, dl]; omega
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d6 : (a * L * (V * E) - b * U).natDegree = 2 * E.natDegree + 64 + v := by
    have h : (a * L * (V * E)).natDegree = 2 * E.natDegree + 64 + v := by
      rw [natDegree_mul (mul_ne_zero an ln) (mul_ne_zero vn en), natDegree_mul an ln, da, dl, d3]; omega
    have l : (b * U).natDegree ≤ 2 * E.natDegree + 32 + v := natDegree_mul_le.trans (by omega)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d7 : (a * L * W - G * U).natDegree = 2 * E.natDegree + 64 + w := by
    have h : (a * L * W).natDegree = 2 * E.natDegree + 64 + w := by
      rw [natDegree_mul (mul_ne_zero an ln) wn, natDegree_mul an ln, da, dl, dw]; omega
    have l : (G * U).natDegree ≤ 2 * E.natDegree + 32 + v := natDegree_mul_le.trans (by omega)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d8 : (a * (T * W + G * N * E ^ 2) - D * U).natDegree = 2 * E.natDegree + 32 + max v w := by
    have tw : (T * W).natDegree = 2 * E.natDegree + 32 + w := by
      rw [natDegree_mul tn wn, dt, dw]; omega
    have nl := nlow G dG
    have lhs : (a * (T * W + G * N * E ^ 2)).natDegree = 2 * E.natDegree + 32 + w := by
      have s : (T * W + G * N * E ^ 2).natDegree = 2 * E.natDegree + 32 + w :=
        (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans tw
      rw [natDegree_mul an (ndne32 s (by omega)), da, s]; omega
    have rhs : (D * U).natDegree = 2 * E.natDegree + 32 + v := by
      rw [natDegree_mul Dn un, dD, du]; omega
    by_cases h : v < w
    · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), lhs]; omega
    · rw [natDegree_sub_eq_right_of_natDegree_lt (by omega), rhs]; omega
  apply uAz8_128 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ _ _ _ _ _ _ _ _ _
    ⟨e2, ndne32 d1 (by omega), ndne32 d2 (by omega), ndne32 d3 (by omega), wn,
      ndne32 d5 (by omega), ndne32 d6 (by omega), ndne32 d7 (by omega), ndne32 d8 (by omega)⟩
    (by rw [d0, d1, d2, d3, dw, d5, d6, d7, d8]; exact uBky_128 _ v w vp vl wp wl nw ne lt) eq

private theorem tri32 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dv : V.natDegree = E.natDegree + v) (dw : W.natDegree = 2 * E.natDegree + w)
    (dn : N.natDegree ≤ 16) (vp : 0 < v) (vl : v < 32) (wp : 0 < w) (wl : w < 64)
    (nw : w ≠ 32) (ne : w ≠ v) (lt : w < v + 32)
    (an : a ≠ 0) (bn : b ≠ 0) (Dn : d - a * h ≠ 0)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dd : d.natDegree = 0) (dg : g.natDegree = 0)
    (dh : h.natDegree = 0)
    (pa : udn128 a) (pb : udn128 b) (pj : udn128 j) (pk : udn128 k) (pm : udn128 m)
    (pn : udn128 n) (pc : udn128 c) (pd : udn128 d) (pg : udn128 g) (ph : udn128 h)
    (pu : udn128 u) (pt : udn128 t)
    (ll : L ^ 2 = T + j * L + k) (tt : T ^ 2 = N + m * T + n * L + t)
    (rv : R = V + (a * L + b * T + c) * E)
    (rw0 : R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : F[X]}
    (px0 : udn128 x₀) (px1 : udn128 x₁) (px2 : udn128 x₂)
    (py0 : udn128 y₀) (py1 : udn128 y₁) (py2 : udn128 y₂)
    (pz0 : udn128 z₀) (pz1 : udn128 z₁) (pz2 : udn128 z₂)
    (eq : x₀ * E ^ 2 + x₁ * L * E ^ 2 + x₂ * T * E ^ 2 +
      y₀ * R * E + y₁ * L * R * E + y₂ * T * R * E +
      z₀ * R ^ 2 + z₁ * L * R ^ 2 + z₂ * T * R ^ 2 = 0) :
    x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ y₀ = 0 ∧ y₁ = 0 ∧ y₂ = 0 ∧ z₀ = 0 ∧ z₁ = 0 ∧ z₂ = 0 := by
  let D := d - a * h
  let G := g - b * h
  have dD : D.natDegree = 0 := by
    have : (a * h).natDegree = 0 := Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
    exact Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
  have dG : G.natDegree = 0 := by
    have : (b * h).natDegree = 0 := Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
    exact Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
  have pD : udn128 D := pd.sub (pa.mul ph)
  have pG : udn128 G := pg.sub (pb.mul ph)
  have q := grid32 en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dD dG
    (pa.mul (((px0.add (pc.mul py0)).add (pu.mul pz0)).add
      ((pk.mul ((pa.mul py1).add (pd.mul pz1))).add (pt.mul ((pb.mul py2).add (pg.mul pz2))))))
    (pa.mul (((px1.add ((pa.mul py0).add (pd.mul pz0))).add ((pc.mul py1).add (pu.mul pz1))).add
      ((pj.mul ((pa.mul py1).add (pd.mul pz1))).add (pn.mul ((pb.mul py2).add (pg.mul pz2))))))
    (pa.mul (((px2.add ((pb.mul py0).add (pg.mul pz0))).add ((pa.mul py1).add (pd.mul pz1))).add
      (((pc.mul py2).add (pu.mul pz2)).add (pm.mul ((pb.mul py2).add (pg.mul pz2))))))
    (pa.mul (py0.add (ph.mul pz0))) (pa.mul pz0)
    ((pb.mul py1).add (((pa.mul py2).add (pg.mul pz1)).add (pd.mul pz2)))
    (py1.add (ph.mul pz1)) pz1 pz2 (by
      unfold help32 G
      rw [rw0, rv] at eq
      linear_combination a * (eq - (a * y₁ + d * z₁) * E ^ 2 * ll - (b * y₂ + g * z₂) * E ^ 2 * tt))
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := q
  simp only [an, mul_eq_zero, false_or] at r0 r1 r2 r3 r4
  simp only [r7, r8, mul_zero, zero_mul, add_zero, sub_zero, zero_add] at r5 r6
  simp only [r4, r6, r7, r8, mul_zero, zero_mul, add_zero, zero_add] at r3
  simp only [r3, r4, r6, r7, r8, mul_zero, zero_mul, add_zero, zero_add] at r5
  simp only [an, mul_eq_zero, false_or] at r5
  simp only [r3, r4, r5, r6, r7, r8, mul_zero, zero_mul, add_zero, zero_add] at r0 r1 r2
  exact ⟨r0, r1, r2, r3, r6, r5, r4, r7, r8⟩

theorem uBAX_128 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dv : V.natDegree = E.natDegree + v) (dw : W.natDegree = 2 * E.natDegree + w)
    (dn : N.natDegree ≤ 16) (vp : 0 < v) (vl : v < 32) (wp : 0 < w) (wl : w < 64)
    (nw : w ≠ 32) (ne : w ≠ v) (lt : w < v + 32)
    (an : a ≠ 0) (bn : b ≠ 0) (Dn : d - a * h ≠ 0)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dd : d.natDegree = 0) (dg : g.natDegree = 0)
    (dh : h.natDegree = 0)
    (pa : udn128 a) (pb : udn128 b) (pj : udn128 j) (pk : udn128 k) (pm : udn128 m)
    (pn : udn128 n) (pc : udn128 c) (pd : udn128 d) (pg : udn128 g) (ph : udn128 h)
    (pu : udn128 u) (pt : udn128 t)
    (ll : L ^ 2 = T + j * L + k) (tt : T ^ 2 = N + m * T + n * L + t)
    (rv : R = V + (a * L + b * T + c) * E)
    (rw0 : R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : F[X])
    (rel : x₀ ^ 128 * E ^ 2 + y₀ ^ 128 * R * E + z₀ ^ 128 * R ^ 2 +
      x₁ ^ 128 * L * E ^ 2 + y₁ ^ 128 * L * R * E + z₁ ^ 128 * L * R ^ 2 +
      x₂ ^ 128 * L ^ 2 * E ^ 2 + y₂ ^ 128 * L ^ 2 * R * E + z₂ ^ 128 * L ^ 2 * R ^ 2 = 0) :
    x₀ = 0 ∧ y₀ = 0 ∧ z₀ = 0 ∧ x₁ = 0 ∧ y₁ = 0 ∧ z₁ = 0 ∧ x₂ = 0 ∧ y₂ = 0 ∧ z₂ = 0 := by
  have pw := udn128.pow (F := F)
  have q := tri32 en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    ((pw x₀).add (pk.mul (pw x₂))) ((pw x₁).add (pj.mul (pw x₂))) (pw x₂)
    ((pw y₀).add (pk.mul (pw y₂))) ((pw y₁).add (pj.mul (pw y₂))) (pw y₂)
    ((pw z₀).add (pk.mul (pw z₂))) ((pw z₁).add (pj.mul (pw z₂))) (pw z₂) (by
      rw [ll] at rel; linear_combination rel)
  obtain ⟨x0, x1, x2, y0, y1, y2, z0, z1, z2⟩ := q
  simp only [x2, y2, z2, mul_zero, add_zero] at x0 x1 y0 y1 z0 z1
  exact ⟨eq_zero_of_pow_eq_zero x0, eq_zero_of_pow_eq_zero y0, eq_zero_of_pow_eq_zero z0,
    eq_zero_of_pow_eq_zero x1, eq_zero_of_pow_eq_zero y1, eq_zero_of_pow_eq_zero z1,
    eq_zero_of_pow_eq_zero x2, eq_zero_of_pow_eq_zero y2, eq_zero_of_pow_eq_zero z2⟩

-- ----------------------------------------------------------------------
-- 2. Halved uBAw_128 (NO d - a*h != 0 needed! For s=4, s=8, s=128 9f)
-- ----------------------------------------------------------------------
private theorem uCno_128 (q v w r : ℕ)
    (vp : q < v + 16) (vl : v < q + 32) (wp : q < w + 16) (wl : w < q + 64)
    (nw : w ≠ q + 32) (ne : w ≠ v) (lt : w < v + 32) (nl : v < w + 32)
    (nv : v ≠ q) (nu : w ≠ q) (dr : r = w ∨ r = max v w) :
    Function.Injective (fun j : Fin 9 =>
      ![q, q + 64, q + 32, v, w, q + 96, 64 + v, 64 + w, 32 + r] j % 128) := by
  have dr0 : q < r + 16 ∧ r < q + 64 ∧ r ≠ q ∧ r ≠ q + 32 ∧ w < r + 32 ∧ v < r + 32 ∧ r < w + 32 ∧ r < v + 32 := by omega
  clear dr; intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

private theorem uCnw_128 {E L T V W N a b D G : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dv : V.natDegree + E.natDegree = v) (dw : W.natDegree = w)
    (dn : N.natDegree ≤ 16) (vn : V ≠ 0) (wn : W ≠ 0)
    (vp : 2 * E.natDegree < v + 16) (vl : v < 2 * E.natDegree + 32)
    (wp : 2 * E.natDegree < w + 16) (wl : w < 2 * E.natDegree + 64)
    (nw : w ≠ 2 * E.natDegree + 32) (ne : w ≠ v) (lt : w < v + 32) (nl : v < w + 32)
    (nv : v ≠ 2 * E.natDegree) (nu : w ≠ 2 * E.natDegree)
    (an : a ≠ 0) (bn : b ≠ 0)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dD : D.natDegree = 0) (dG : G.natDegree = 0)
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : F[X]}
    (p₀ : udn128 x₀) (p₁ : udn128 x₁) (p₂ : udn128 x₂)
    (p₃ : udn128 x₃) (p₄ : udn128 x₄) (p₅ : udn128 x₅)
    (p₆ : udn128 x₆) (p₇ : udn128 x₇) (p₈ : udn128 x₈)
    (eq : x₀ * E ^ 2 + x₁ * (L * E ^ 2) + x₂ * (T * E ^ 2) + x₃ * (V * E) + x₄ * W +
      x₅ * (a * L * T * E ^ 2 + help32 T V N E b) +
      x₆ * (a * L * (V * E) - b * help32 T V N E b) +
      x₇ * (a * L * W - G * help32 T V N E b) +
      x₈ * (a * (T * W + G * N * E ^ 2) - D * help32 T V N E b) = 0) :
    x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 ∧ x₅ = 0 ∧ x₆ = 0 ∧ x₇ = 0 ∧ x₈ = 0 := by
  have ln := ndne32 dl (by decide)
  have tn := ndne32 dt (by decide)
  have e2 := pow_ne_zero 2 en
  let U := help32 T V N E b
  have d0 : (E ^ 2).natDegree = 2 * E.natDegree := natDegree_pow E 2
  have d1 : (L * E ^ 2).natDegree = 2 * E.natDegree + 64 := by rw [natDegree_mul ln e2, d0, dl]; omega
  have d2 : (T * E ^ 2).natDegree = 2 * E.natDegree + 32 := by rw [natDegree_mul tn e2, d0, dt]; omega
  have d3 : (V * E).natDegree = v := by rw [natDegree_mul vn en, dv]
  have nlow (c : F[X]) (hc : c.natDegree = 0) : (c * N * E ^ 2).natDegree ≤ 2 * E.natDegree + 16 :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have du : U.natDegree = 32 + v := by
    have h : (T * (V * E)).natDegree = 32 + v := by
      rw [natDegree_mul tn (mul_ne_zero vn en), dt, d3]
    have := nlow b db; unfold U help32
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have un := ndne32 du (by omega)
  have d5 : (a * L * T * E ^ 2 + U).natDegree = 2 * E.natDegree + 96 := by
    have h : (a * L * T * E ^ 2).natDegree = 2 * E.natDegree + 96 := by
      rw [natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
        natDegree_mul (mul_ne_zero an ln) tn, natDegree_mul an ln, d0, dt, da, dl]; omega
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d6 : (a * L * (V * E) - b * U).natDegree = 64 + v := by
    have h : (a * L * (V * E)).natDegree = 64 + v := by
      rw [natDegree_mul (mul_ne_zero an ln) (mul_ne_zero vn en), natDegree_mul an ln, da, dl, d3]; try omega
    have l : (b * U).natDegree ≤ 32 + v := natDegree_mul_le.trans (by omega)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d7 : (a * L * W - G * U).natDegree = 64 + w := by
    have h : (a * L * W).natDegree = 64 + w := by
      rw [natDegree_mul (mul_ne_zero an ln) wn, natDegree_mul an ln, da, dl, dw]; try omega
    have l : (G * U).natDegree ≤ 32 + v := natDegree_mul_le.trans (by omega)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have tw : (T * W).natDegree = 32 + w := by rw [natDegree_mul tn wn, dt, dw]
  have lhs : (a * (T * W + G * N * E ^ 2)).natDegree = 32 + w := by
    have nl := nlow G dG
    have s : (T * W + G * N * E ^ 2).natDegree = 32 + w :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans tw
    rw [natDegree_mul an (ndne32 s (by omega)), da, s]; omega
  obtain ⟨r, dr, d8⟩ : ∃ r, (r = w ∨ r = max v w) ∧ (a * (T * W + G * N * E ^ 2) - D * U).natDegree = 32 + r := by
    by_cases Dz : D = 0
    · refine ⟨w, .inl rfl, ?_⟩; simp [Dz, lhs]
    · have rhs : (D * U).natDegree = 32 + v := by rw [natDegree_mul Dz un, dD, du]; omega
      refine ⟨max v w, .inr rfl, ?_⟩
      by_cases h : v < w
      · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), lhs]; omega
      · rw [natDegree_sub_eq_right_of_natDegree_lt (by omega), rhs]; omega
  apply uAz8_128 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ _ _ _ _ _ _ _ _ _
    ⟨e2, ndne32 d1 (by omega), ndne32 d2 (by omega), mul_ne_zero vn en, wn,
      ndne32 d5 (by omega), ndne32 d6 (by omega), ndne32 d7 (by omega), ndne32 d8 (by omega)⟩
    (by rw [d0, d1, d2, d3, dw, d5, d6, d7, d8]
        exact uCno_128 _ v w r vp vl wp wl nw ne lt nl nv nu dr) eq

theorem uBAw_128 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dv : V.natDegree + E.natDegree = v) (dw : W.natDegree = w)
    (dn : N.natDegree ≤ 16) (vn : V ≠ 0) (wn : W ≠ 0)
    (vp : 2 * E.natDegree < v + 16) (vl : v < 2 * E.natDegree + 32)
    (wp : 2 * E.natDegree < w + 16) (wl : w < 2 * E.natDegree + 64)
    (nw : w ≠ 2 * E.natDegree + 32) (ne : w ≠ v) (lt : w < v + 32) (nl : v < w + 32)
    (nv : v ≠ 2 * E.natDegree) (nu : w ≠ 2 * E.natDegree)
    (an : a ≠ 0) (bn : b ≠ 0)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dd : d.natDegree = 0) (dg : g.natDegree = 0)
    (dh : h.natDegree = 0)
    (pa : udn128 a) (pb : udn128 b) (pj : udn128 j) (pk : udn128 k) (pm : udn128 m)
    (pn : udn128 n) (pc : udn128 c) (pd : udn128 d) (pg : udn128 g) (ph : udn128 h)
    (pu : udn128 u) (pt : udn128 t)
    (ll : L ^ 2 = T + j * L + k) (tt : T ^ 2 = N + m * T + n * L + t)
    (rv : R = V + (a * L + b * T + c) * E)
    (rw0 : R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : F[X])
    (rel : x₀ ^ 128 * E ^ 2 + y₀ ^ 128 * R * E + z₀ ^ 128 * R ^ 2 +
      x₁ ^ 128 * L * E ^ 2 + y₁ ^ 128 * L * R * E + z₁ ^ 128 * L * R ^ 2 +
      x₂ ^ 128 * L ^ 2 * E ^ 2 + y₂ ^ 128 * L ^ 2 * R * E + z₂ ^ 128 * L ^ 2 * R ^ 2 = 0) :
    x₀ = 0 ∧ y₀ = 0 ∧ z₀ = 0 ∧ x₁ = 0 ∧ y₁ = 0 ∧ z₁ = 0 ∧ x₂ = 0 ∧ y₂ = 0 ∧ z₂ = 0 := by
  let D := d - a * h
  let G := g - b * h
  have dD : D.natDegree = 0 := by
    have : (a * h).natDegree = 0 := Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
    exact Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
  have dG : G.natDegree = 0 := by
    have : (b * h).natDegree = 0 := Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
    exact Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
  have pD : udn128 D := pd.sub (pa.mul ph)
  have pG : udn128 G := pg.sub (pb.mul ph)
  have pw := udn128.pow (F := F)
  let X0 := x₀ ^ 128 + k * x₂ ^ 128
  let X1 := x₁ ^ 128 + j * x₂ ^ 128
  let X2 := x₂ ^ 128
  let Y0 := y₀ ^ 128 + k * y₂ ^ 128
  let Y1 := y₁ ^ 128 + j * y₂ ^ 128
  let Y2 := y₂ ^ 128
  let Z0 := z₀ ^ 128 + k * z₂ ^ 128
  let Z1 := z₁ ^ 128 + j * z₂ ^ 128
  let Z2 := z₂ ^ 128
  have px0 : udn128 X0 := (pw x₀).add (pk.mul (pw x₂))
  have px1 : udn128 X1 := (pw x₁).add (pj.mul (pw x₂))
  have px2 : udn128 X2 := pw x₂
  have py0 : udn128 Y0 := (pw y₀).add (pk.mul (pw y₂))
  have py1 : udn128 Y1 := (pw y₁).add (pj.mul (pw y₂))
  have py2 : udn128 Y2 := pw y₂
  have pz0 : udn128 Z0 := (pw z₀).add (pk.mul (pw z₂))
  have pz1 : udn128 Z1 := (pw z₁).add (pj.mul (pw z₂))
  have pz2 : udn128 Z2 := pw z₂
  have q := uCnw_128 en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
    (pa.mul (((px0.add (pc.mul py0)).add (pu.mul pz0)).add
      ((pk.mul ((pa.mul py1).add (pd.mul pz1))).add (pt.mul ((pb.mul py2).add (pg.mul pz2))))))
    (pa.mul (((px1.add ((pa.mul py0).add (pd.mul pz0))).add ((pc.mul py1).add (pu.mul pz1))).add
      ((pj.mul ((pa.mul py1).add (pd.mul pz1))).add (pn.mul ((pb.mul py2).add (pg.mul pz2))))))
    (pa.mul (((px2.add ((pb.mul py0).add (pg.mul pz0))).add ((pa.mul py1).add (pd.mul pz1))).add
      (((pc.mul py2).add (pu.mul pz2)).add (pm.mul ((pb.mul py2).add (pg.mul pz2))))))
    (pa.mul (py0.add (ph.mul pz0))) (pa.mul pz0)
    ((pb.mul py1).add (((pa.mul py2).add (pg.mul pz1)).add (pd.mul pz2)))
    (py1.add (ph.mul pz1)) pz1 pz2 (by
      unfold help32 D G X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2
      rw [ll] at rel
      rw [rw0, rv] at rel
      linear_combination a * (rel - (a * (y₁ ^ 128 + j * y₂ ^ 128) + d * (z₁ ^ 128 + j * z₂ ^ 128)) * E ^ 2 * ll -
        (b * y₂ ^ 128 + g * z₂ ^ 128) * E ^ 2 * tt))
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := q
  simp only [an, mul_eq_zero, false_or] at r0 r1 r2 r3 r4
  simp only [r7, r8, mul_zero, zero_mul, add_zero, sub_zero, zero_add] at r5 r6
  simp only [r4, r6, r7, r8, mul_zero, zero_mul, add_zero, zero_add] at r3
  simp only [r3, r4, r6, r7, r8, mul_zero, zero_mul, add_zero, zero_add] at r5
  simp only [an, mul_eq_zero, false_or] at r5
  simp only [r3, r4, r5, r6, r7, r8, mul_zero, zero_mul, add_zero, zero_add] at r0 r1 r2
  dsimp only [X0, X1, X2, Y0, Y1, Y2, Z0, Z1, Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  simp only [r2, r5, r8, mul_zero, add_zero] at r0 r1 r3 r6 r4 r7
  exact ⟨eq_zero_of_pow_eq_zero r0, eq_zero_of_pow_eq_zero r3, eq_zero_of_pow_eq_zero r4,
    eq_zero_of_pow_eq_zero r1, eq_zero_of_pow_eq_zero r6, eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2, eq_zero_of_pow_eq_zero r5, eq_zero_of_pow_eq_zero r8⟩

-- ----------------------------------------------------------------------
-- 3. Triangular uBAX_hi_128: ALL s > 32, ¬(16 ∣ s), BOTH a ≠ 0 (s ≠ 64) AND a = 0!
-- ----------------------------------------------------------------------
private theorem sep_hi_128 (q s d7 : ℕ) (hs : 32 < s) (n16 : ¬ 16 ∣ s)
    (hd7 : d7 = 32 + s ∨ (s < 64 ∧ d7 = 96)) :
    Function.Injective (fun j : Fin 9 =>
      ![q, q + 64, q + 32, q + s, q + 2 * s, q + 64 + s, q + 64 + 2 * s, q + d7, q + 32 + 2 * s] j % 128) := by
  have hm : s % 16 ≠ 0 := fun h => n16 (Nat.dvd_of_mod_eq_zero h)
  rcases hd7 with rfl | ⟨hlt, rfl⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
  · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

theorem uBAX_hi_128 {E L T R V W a b c d g h u j k : F[X]} {s : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dv : V.natDegree = E.natDegree + s) (dw : W.natDegree = 2 * E.natDegree + 2 * s)
    (hs : 32 < s) (n16 : ¬ 16 ∣ s) (h64 : a ≠ 0 → s ≠ 64)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dd : d.natDegree = 0)
    (dg : g.natDegree = 0) (dh : h.natDegree = 0)
    (pa : udn128 a) (pj : udn128 j) (pk : udn128 k) (pc : udn128 c) (pu : udn128 u)
    (ll : L ^ 2 = T + j * L + k)
    (rv : R = V + (a * L + b * T + c) * E)
    (rw0 : R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : F[X])
    (rel : x₀ ^ 128 * E ^ 2 + y₀ ^ 128 * R * E + z₀ ^ 128 * R ^ 2 +
      x₁ ^ 128 * L * E ^ 2 + y₁ ^ 128 * L * R * E + z₁ ^ 128 * L * R ^ 2 +
      x₂ ^ 128 * L ^ 2 * E ^ 2 + y₂ ^ 128 * L ^ 2 * R * E + z₂ ^ 128 * L ^ 2 * R ^ 2 = 0) :
    x₀ = 0 ∧ y₀ = 0 ∧ z₀ = 0 ∧ x₁ = 0 ∧ y₁ = 0 ∧ z₁ = 0 ∧ x₂ = 0 ∧ y₂ = 0 ∧ z₂ = 0 := by
  have ln := ndne32 dl (by decide)
  have tn := ndne32 dt (by decide)
  have vn := ndne32 dv (by omega)
  have wn := ndne32 dw (by omega)
  have e2 := pow_ne_zero 2 en
  let Q1 := V * E + b * T * E ^ 2
  let Q2 := W + h * (V * E) + d * L * E ^ 2 + g * T * E ^ 2
  let TR := T * (V * E + a * L * E ^ 2 + b * T * E ^ 2)
  have d0 : (E ^ 2).natDegree = 2 * E.natDegree := natDegree_pow E 2
  have d1 : (L * E ^ 2).natDegree = 2 * E.natDegree + 64 := by rw [natDegree_mul ln e2, d0, dl]; omega
  have d2 : (T * E ^ 2).natDegree = 2 * E.natDegree + 32 := by rw [natDegree_mul tn e2, d0, dt]; omega
  have dve : (V * E).natDegree = 2 * E.natDegree + s := by rw [natDegree_mul vn en, dv]; omega
  have dq1 : Q1.natDegree = 2 * E.natDegree + s := by
    have l : (b * T * E ^ 2).natDegree ≤ 2 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold Q1; exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dve
  have q1n := ndne32 dq1 (by omega)
  have dq2 : Q2.natDegree = 2 * E.natDegree + 2 * s := by
    have l1 : (h * (V * E)).natDegree ≤ 2 * E.natDegree + s := natDegree_mul_le.trans (by omega)
    have l2 : (d * L * E ^ 2).natDegree ≤ 2 * E.natDegree + 64 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    have l3 : (g * T * E ^ 2).natDegree ≤ 2 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    have h1 : (W + h * (V * E)).natDegree = 2 * E.natDegree + 2 * s :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dw
    have h2 : (W + h * (V * E) + d * L * E ^ 2).natDegree = 2 * E.natDegree + 2 * s :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
    unfold Q2; exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h2
  have q2n := ndne32 dq2 (by omega)
  have dlq1 : (L * Q1).natDegree = 2 * E.natDegree + 64 + s := by
    rw [natDegree_mul ln q1n, dl, dq1]; omega
  have dlq2 : (L * Q2).natDegree = 2 * E.natDegree + 64 + 2 * s := by
    rw [natDegree_mul ln q2n, dl, dq2]; omega
  have dtq2 : (T * Q2).natDegree = 2 * E.natDegree + 32 + 2 * s := by
    rw [natDegree_mul tn q2n, dt, dq2]; omega
  obtain ⟨d7, hd7, dtr⟩ : ∃ d7, (d7 = 32 + s ∨ (s < 64 ∧ d7 = 96)) ∧ TR.natDegree = 2 * E.natDegree + d7 := by
    have lbt : (b * T * E ^ 2).natDegree ≤ 2 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    by_cases az : a = 0
    · refine ⟨32 + s, .inl rfl, ?_⟩
      have s1 : (V * E + a * L * E ^ 2 + b * T * E ^ 2).natDegree = 2 * E.natDegree + s := by
        simp only [az, zero_mul, add_zero]
        exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dve
      unfold TR; rw [natDegree_mul tn (ndne32 s1 (by omega)), dt, s1]; omega
    · have hl : (a * L * E ^ 2).natDegree = 2 * E.natDegree + 64 := by
        rw [natDegree_mul (mul_ne_zero az ln) e2, natDegree_mul az ln, da, dl, d0]; omega
      have hne64 := h64 az
      by_cases hlt : s < 64
      · refine ⟨96, .inr ⟨hlt, rfl⟩, ?_⟩
        have s1 : (V * E + a * L * E ^ 2).natDegree = 2 * E.natDegree + 64 :=
          (natDegree_add_eq_right_of_natDegree_lt (by omega)).trans hl
        have s2 : (V * E + a * L * E ^ 2 + b * T * E ^ 2).natDegree = 2 * E.natDegree + 64 :=
          (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans s1
        unfold TR; rw [natDegree_mul tn (ndne32 s2 (by omega)), dt, s2]; omega
      · refine ⟨32 + s, .inl rfl, ?_⟩
        have s1 : (V * E + a * L * E ^ 2).natDegree = 2 * E.natDegree + s :=
          (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dve
        have s2 : (V * E + a * L * E ^ 2 + b * T * E ^ 2).natDegree = 2 * E.natDegree + s :=
          (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans s1
        unfold TR; rw [natDegree_mul tn (ndne32 s2 (by omega)), dt, s2]; omega
  have pw := udn128.pow (F := F)
  let X0 := x₀ ^ 128 + k * x₂ ^ 128; let X1 := x₁ ^ 128 + j * x₂ ^ 128; let X2 := x₂ ^ 128
  let Y0 := y₀ ^ 128 + k * y₂ ^ 128; let Y1 := y₁ ^ 128 + j * y₂ ^ 128; let Y2 := y₂ ^ 128
  let Z0 := z₀ ^ 128 + k * z₂ ^ 128; let Z1 := z₁ ^ 128 + j * z₂ ^ 128; let Z2 := z₂ ^ 128
  have px0 : udn128 X0 := (pw x₀).add (pk.mul (pw x₂))
  have px1 : udn128 X1 := (pw x₁).add (pj.mul (pw x₂))
  have px2 : udn128 X2 := pw x₂
  have py0 : udn128 Y0 := (pw y₀).add (pk.mul (pw y₂))
  have py1 : udn128 Y1 := (pw y₁).add (pj.mul (pw y₂))
  have py2 : udn128 Y2 := pw y₂
  have pz0 : udn128 Z0 := (pw z₀).add (pk.mul (pw z₂))
  have pz1 : udn128 Z1 := (pw z₁).add (pj.mul (pw z₂))
  have pz2 : udn128 Z2 := pw z₂
  have q := uAz8_128
    (((px0.add (pc.mul py0)).add ((pa.mul pk).mul py1)).add (pu.mul pz0))
    (((px1.add (pa.mul py0)).add (((pa.mul pj).add pc).mul py1)).add (pu.mul pz1))
    (((px2.add (pa.mul py1)).add (pc.mul py2)).add (pu.mul pz2))
    py0 pz0 py1 pz1 py2 pz2
    (E ^ 2) (L * E ^ 2) (T * E ^ 2) Q1 Q2 (L * Q1) (L * Q2) TR (T * Q2)
    ⟨e2, ndne32 d1 (by omega), ndne32 d2 (by omega), q1n, q2n,
      ndne32 dlq1 (by omega), ndne32 dlq2 (by omega), ndne32 dtr (by omega), ndne32 dtq2 (by omega)⟩
    (by rw [d0, d1, d2, dq1, dq2, dlq1, dlq2, dtr, dtq2]; exact sep_hi_128 _ s d7 hs n16 hd7)
    (by
      unfold Q1 Q2 TR X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2
      rw [ll] at rel; rw [rw0, rv] at rel
      linear_combination rel - a * (y₁ ^ 128 + j * y₂ ^ 128) * E ^ 2 * ll)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := q
  simp only [r3, r4, r5, r6, r7, r8, mul_zero, zero_mul, add_zero] at r0 r1 r2
  dsimp only [X0, X1, X2, Y0, Y1, Y2, Z0, Z1, Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  simp only [r2, r7, r8, mul_zero, add_zero] at r0 r1 r3 r4 r5 r6
  exact ⟨eq_zero_of_pow_eq_zero r0, eq_zero_of_pow_eq_zero r3, eq_zero_of_pow_eq_zero r4,
    eq_zero_of_pow_eq_zero r1, eq_zero_of_pow_eq_zero r5, eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r2, eq_zero_of_pow_eq_zero r7, eq_zero_of_pow_eq_zero r8⟩

-- ----------------------------------------------------------------------
-- 4. Special 9f cases: uBAw_b0_128 (b = 0, a != 0) & uBAw_a0_128 (a = 0, b != 0, d != 0)
-- ----------------------------------------------------------------------
private theorem sep_b0_128 (q v w : ℕ) (vp : 0 < v) (vl : v < 32) (vw : v < w) (wl : w < 64)
    (nw : w ≠ 32) (lt : w < v + 32) :
    Function.Injective (fun j : Fin 9 =>
      ![q, q + 64, q + 32, q + v, q + 64 + v, q + 96, q + w, q + 64 + w, q + 32 + w] j % 128) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

theorem uBAw_b0_128 {E L T R V W N a c d g h u j k m n t : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dv : V.natDegree = E.natDegree + v) (dw : W.natDegree = 2 * E.natDegree + w)
    (dn : N.natDegree ≤ 16) (vp : 0 < v) (vl : v < 32) (vw : v < w) (wl : w < 64)
    (nw : w ≠ 32) (lt : w < v + 32) (an : a ≠ 0)
    (da : a.natDegree = 0) (dd : d.natDegree = 0) (dg : g.natDegree = 0) (dh : h.natDegree = 0)
    (pa : udn128 a) (pj : udn128 j) (pk : udn128 k) (pm : udn128 m) (pn : udn128 n)
    (pc : udn128 c) (pd : udn128 d) (pg : udn128 g) (ph : udn128 h) (pu : udn128 u) (pt : udn128 t)
    (ll : L ^ 2 = T + j * L + k) (tt : T ^ 2 = N + m * T + n * L + t)
    (rv : R = V + (a * L + c) * E)
    (rw0 : R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : F[X])
    (rel : x₀ ^ 128 * E ^ 2 + y₀ ^ 128 * R * E + z₀ ^ 128 * R ^ 2 +
      x₁ ^ 128 * L * E ^ 2 + y₁ ^ 128 * L * R * E + z₁ ^ 128 * L * R ^ 2 +
      x₂ ^ 128 * L ^ 2 * E ^ 2 + y₂ ^ 128 * L ^ 2 * R * E + z₂ ^ 128 * L ^ 2 * R ^ 2 = 0) :
    x₀ = 0 ∧ y₀ = 0 ∧ z₀ = 0 ∧ x₁ = 0 ∧ y₁ = 0 ∧ z₁ = 0 ∧ x₂ = 0 ∧ y₂ = 0 ∧ z₂ = 0 := by
  have ln := ndne32 dl (by decide)
  have tn := ndne32 dt (by decide)
  have vn := ndne32 dv (by omega)
  have wn := ndne32 dw (by omega)
  have e2 := pow_ne_zero 2 en
  let Q1 := V * E
  let TR := a * L * T * E ^ 2 + T * (V * E)
  let Q2 := W + h * (V * E)
  let LQ2 := a * (L * Q2) - g * T * (V * E)
  let TQ2 := a * (T * Q2 + g * N * E ^ 2) - d * T * (V * E)
  have d0 : (E ^ 2).natDegree = 2 * E.natDegree := natDegree_pow E 2
  have d1 : (L * E ^ 2).natDegree = 2 * E.natDegree + 64 := by rw [natDegree_mul ln e2, d0, dl]; omega
  have d2 : (T * E ^ 2).natDegree = 2 * E.natDegree + 32 := by rw [natDegree_mul tn e2, d0, dt]; omega
  have dq1 : Q1.natDegree = 2 * E.natDegree + v := by unfold Q1; rw [natDegree_mul vn en, dv]; omega
  have hve : (V * E).natDegree = 2 * E.natDegree + v := dq1
  have q1n := ndne32 dq1 (by omega)
  have dlq1 : (L * Q1).natDegree = 2 * E.natDegree + 64 + v := by rw [natDegree_mul ln q1n, dl, dq1]; omega
  have dtr : TR.natDegree = 2 * E.natDegree + 96 := by
    have h1 : (a * L * T * E ^ 2).natDegree = 2 * E.natDegree + 96 := by
      rw [natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
        natDegree_mul (mul_ne_zero an ln) tn, natDegree_mul an ln, da, dl, dt, d0]; omega
    have h2 : (T * (V * E)).natDegree = 2 * E.natDegree + 32 + v := by
      rw [natDegree_mul tn q1n, dt, dq1]; omega
    unfold TR; exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have dq2 : Q2.natDegree = 2 * E.natDegree + w := by
    have l : (h * (V * E)).natDegree ≤ 2 * E.natDegree + v := natDegree_mul_le.trans (by omega)
    unfold Q2; exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dw
  have q2n := ndne32 dq2 (by omega)
  have dlq2 : LQ2.natDegree = 2 * E.natDegree + 64 + w := by
    have h1 : (a * (L * Q2)).natDegree = 2 * E.natDegree + 64 + w := by
      rw [natDegree_mul an (mul_ne_zero ln q2n), natDegree_mul ln q2n, da, dl, dq2]; omega
    have h2 : (g * T * (V * E)).natDegree ≤ 2 * E.natDegree + 32 + v :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw [dg, dt, hve]; omega))
    unfold LQ2; exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h1
  have dtq2 : TQ2.natDegree = 2 * E.natDegree + 32 + w := by
    have h1 : (T * Q2).natDegree = 2 * E.natDegree + 32 + w := by rw [natDegree_mul tn q2n, dt, dq2]; omega
    have l1 : (g * N * E ^ 2).natDegree ≤ 2 * E.natDegree + 16 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw [dg, d0]; omega))
    have s1 : (T * Q2 + g * N * E ^ 2).natDegree = 2 * E.natDegree + 32 + w :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
    have h2 : (a * (T * Q2 + g * N * E ^ 2)).natDegree = 2 * E.natDegree + 32 + w := by
      rw [natDegree_mul an (ndne32 s1 (by omega)), da, s1]; omega
    have l2 : (d * T * (V * E)).natDegree ≤ 2 * E.natDegree + 32 + v :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw [dd, dt, hve]; omega))
    unfold TQ2; exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h2
  have pw := udn128.pow (F := F)
  let X0 := x₀ ^ 128 + k * x₂ ^ 128; let X1 := x₁ ^ 128 + j * x₂ ^ 128; let X2 := x₂ ^ 128
  let Y0 := y₀ ^ 128 + k * y₂ ^ 128; let Y1 := y₁ ^ 128 + j * y₂ ^ 128; let Y2 := y₂ ^ 128
  let Z0 := z₀ ^ 128 + k * z₂ ^ 128; let Z1 := z₁ ^ 128 + j * z₂ ^ 128; let Z2 := z₂ ^ 128
  have px0 : udn128 X0 := (pw x₀).add (pk.mul (pw x₂))
  have px1 : udn128 X1 := (pw x₁).add (pj.mul (pw x₂))
  have px2 : udn128 X2 := pw x₂
  have py0 : udn128 Y0 := (pw y₀).add (pk.mul (pw y₂))
  have py1 : udn128 Y1 := (pw y₁).add (pj.mul (pw y₂))
  have py2 : udn128 Y2 := pw y₂
  have pz0 : udn128 Z0 := (pw z₀).add (pk.mul (pw z₂))
  have pz1 : udn128 Z1 := (pw z₁).add (pj.mul (pw z₂))
  have pz2 : udn128 Z2 := pw z₂
  have q := uAz8_128
    (pa.mul (((px0.add (pc.mul py0)).add (pu.mul pz0)).add
      ((pk.mul ((pa.mul py1).add (pd.mul pz1))).add (pt.mul (pg.mul pz2)))))
    (pa.mul (((px1.add ((pa.mul py0).add (pd.mul pz0))).add ((pc.mul py1).add (pu.mul pz1))).add
      ((pj.mul ((pa.mul py1).add (pd.mul pz1))).add (pn.mul (pg.mul pz2)))))
    (pa.mul (((px2.add (pg.mul pz0)).add ((pa.mul py1).add (pd.mul pz1))).add
      (((pc.mul py2).add (pu.mul pz2)).add (pm.mul (pg.mul pz2)))))
    (pa.mul py0) (pa.mul py1) ((pa.mul py2).add ((pg.mul pz1).add (pd.mul pz2)))
    (pa.mul pz0) pz1 pz2
    (E ^ 2) (L * E ^ 2) (T * E ^ 2) Q1 (L * Q1) TR Q2 LQ2 TQ2
    ⟨e2, ndne32 d1 (by omega), ndne32 d2 (by omega), q1n, ndne32 dlq1 (by omega),
      ndne32 dtr (by omega), q2n, ndne32 dlq2 (by omega), ndne32 dtq2 (by omega)⟩
    (by rw [d0, d1, d2, dq1, dlq1, dtr, dq2, dlq2, dtq2]; exact sep_b0_128 _ v w vp vl vw wl nw lt)
    (by
      unfold Q1 TR Q2 LQ2 TQ2 X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2
      rw [ll] at rel; rw [rw0, rv] at rel
      linear_combination a * (rel - (a * (y₁ ^ 128 + j * y₂ ^ 128) + d * (z₁ ^ 128 + j * z₂ ^ 128)) * E ^ 2 * ll -
        g * z₂ ^ 128 * E ^ 2 * tt))
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := q
  simp only [an, mul_eq_zero, false_or] at r0 r1 r2 r3 r4 r6
  simp only [r7, r8, mul_zero, zero_mul, add_zero] at r5
  simp only [an, mul_eq_zero, false_or] at r5
  simp only [r3, r4, r5, r6, r7, r8, mul_zero, zero_mul, add_zero] at r0 r1 r2
  dsimp only [X0, X1, X2, Y0, Y1, Y2, Z0, Z1, Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  simp only [r2, r5, r8, mul_zero, add_zero] at r0 r1 r3 r4 r6 r7
  exact ⟨eq_zero_of_pow_eq_zero r0, eq_zero_of_pow_eq_zero r3, eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r1, eq_zero_of_pow_eq_zero r4, eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2, eq_zero_of_pow_eq_zero r5, eq_zero_of_pow_eq_zero r8⟩

private theorem sep_a0_128 (q v w : ℕ) (vp : 16 ≤ v) (vl : v < 32) (vw : v < w) (wl : w < 64)
    (nw : w ≠ 32) (lt : w < v + 32) :
    Function.Injective (fun j : Fin 9 =>
      ![q, q + 64, q + 32, q + v, q + 96, q + 32 + v, q + w, q + 64 + w, q + 64 + v] j % 128) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

theorem uBAw_a0_128 {E L T R V W N b c d g h u j k m n t : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dv : V.natDegree = E.natDegree + v) (dw : W.natDegree = 2 * E.natDegree + w)
    (dn : N.natDegree ≤ 16) (vp : 16 ≤ v) (vl : v < 32) (vw : v < w) (wl : w < 64)
    (nw : w ≠ 32) (lt : w < v + 32) (bn : b ≠ 0) (dnz : d ≠ 0)
    (db : b.natDegree = 0) (dd : d.natDegree = 0) (dg : g.natDegree = 0) (dh : h.natDegree = 0)
    (pb : udn128 b) (pj : udn128 j) (pk : udn128 k) (pm : udn128 m) (pn : udn128 n)
    (pc : udn128 c) (pd : udn128 d) (pg : udn128 g) (ph : udn128 h) (pu : udn128 u) (pt : udn128 t)
    (ll : L ^ 2 = T + j * L + k) (tt : T ^ 2 = N + m * T + n * L + t)
    (rv : R = V + (b * T + c) * E)
    (rw0 : R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : F[X])
    (rel : x₀ ^ 128 * E ^ 2 + y₀ ^ 128 * R * E + z₀ ^ 128 * R ^ 2 +
      x₁ ^ 128 * L * E ^ 2 + y₁ ^ 128 * L * R * E + z₁ ^ 128 * L * R ^ 2 +
      x₂ ^ 128 * L ^ 2 * E ^ 2 + y₂ ^ 128 * L ^ 2 * R * E + z₂ ^ 128 * L ^ 2 * R ^ 2 = 0) :
    x₀ = 0 ∧ y₀ = 0 ∧ z₀ = 0 ∧ x₁ = 0 ∧ y₁ = 0 ∧ z₁ = 0 ∧ x₂ = 0 ∧ y₂ = 0 ∧ z₂ = 0 := by
  have ln := ndne32 dl (by decide)
  have tn := ndne32 dt (by decide)
  have vn := ndne32 dv (by omega)
  have wn := ndne32 dw (by omega)
  have e2 := pow_ne_zero 2 en
  let Q1 := V * E
  let LR := b * L * T * E ^ 2 + L * (V * E)
  let TQ1 := T * (V * E) + b * N * E ^ 2
  let Q2 := W + h * (V * E)
  let LQ2 := b * (L * Q2) - g * L * (V * E)
  let TQ2 := b * (T * Q2 + g * N * E ^ 2) - d * L * (V * E)
  have d0 : (E ^ 2).natDegree = 2 * E.natDegree := natDegree_pow E 2
  have d1 : (L * E ^ 2).natDegree = 2 * E.natDegree + 64 := by rw [natDegree_mul ln e2, d0, dl]; omega
  have d2 : (T * E ^ 2).natDegree = 2 * E.natDegree + 32 := by rw [natDegree_mul tn e2, d0, dt]; omega
  have dq1 : Q1.natDegree = 2 * E.natDegree + v := by unfold Q1; rw [natDegree_mul vn en, dv]; omega
  have hve : (V * E).natDegree = 2 * E.natDegree + v := dq1
  have q1n := ndne32 dq1 (by omega)
  have dlr : LR.natDegree = 2 * E.natDegree + 96 := by
    have h1 : (b * L * T * E ^ 2).natDegree = 2 * E.natDegree + 96 := by
      rw [natDegree_mul (mul_ne_zero (mul_ne_zero bn ln) tn) e2,
        natDegree_mul (mul_ne_zero bn ln) tn, natDegree_mul bn ln, db, dl, dt, d0]; omega
    have h2 : (L * (V * E)).natDegree = 2 * E.natDegree + 64 + v := by
      rw [natDegree_mul ln q1n, dl, dq1]; omega
    unfold LR; exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have dtq1 : TQ1.natDegree = 2 * E.natDegree + 32 + v := by
    have h1 : (T * (V * E)).natDegree = 2 * E.natDegree + 32 + v := by rw [natDegree_mul tn q1n, dt, dq1]; omega
    have l1 : (b * N * E ^ 2).natDegree ≤ 2 * E.natDegree + 16 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw [db, d0]; omega))
    unfold TQ1; exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have dq2 : Q2.natDegree = 2 * E.natDegree + w := by
    have l : (h * (V * E)).natDegree ≤ 2 * E.natDegree + v := natDegree_mul_le.trans (by omega)
    unfold Q2; exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dw
  have q2n := ndne32 dq2 (by omega)
  have dlq2 : LQ2.natDegree = 2 * E.natDegree + 64 + w := by
    have h1 : (b * (L * Q2)).natDegree = 2 * E.natDegree + 64 + w := by
      rw [natDegree_mul bn (mul_ne_zero ln q2n), natDegree_mul ln q2n, db, dl, dq2]; omega
    have h2 : (g * L * (V * E)).natDegree ≤ 2 * E.natDegree + 64 + v :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw [dg, dl, hve]; omega))
    unfold LQ2; exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h1
  have dtq2 : TQ2.natDegree = 2 * E.natDegree + 64 + v := by
    have h1 : (b * (T * Q2 + g * N * E ^ 2)).natDegree ≤ 2 * E.natDegree + 32 + w := by
      have s1 : (T * Q2).natDegree = 2 * E.natDegree + 32 + w := by rw [natDegree_mul tn q2n, dt, dq2]; omega
      have s2 : (g * N * E ^ 2).natDegree ≤ 2 * E.natDegree + 16 :=
        natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by rw [dg, d0]; omega))
      exact natDegree_mul_le.trans (by have := natDegree_add_le (T * Q2) (g * N * E ^ 2); omega)
    have h2 : (d * L * (V * E)).natDegree = 2 * E.natDegree + 64 + v := by
      rw [natDegree_mul (mul_ne_zero dnz ln) q1n, natDegree_mul dnz ln, dd, dl, dq1]; omega
    unfold TQ2; exact (natDegree_sub_eq_right_of_natDegree_lt (by omega)).trans h2
  have pw := udn128.pow (F := F)
  let X0 := x₀ ^ 128 + k * x₂ ^ 128; let X1 := x₁ ^ 128 + j * x₂ ^ 128; let X2 := x₂ ^ 128
  let Y0 := y₀ ^ 128 + k * y₂ ^ 128; let Y1 := y₁ ^ 128 + j * y₂ ^ 128; let Y2 := y₂ ^ 128
  let Z0 := z₀ ^ 128 + k * z₂ ^ 128; let Z1 := z₁ ^ 128 + j * z₂ ^ 128; let Z2 := z₂ ^ 128
  have px0 : udn128 X0 := (pw x₀).add (pk.mul (pw x₂))
  have px1 : udn128 X1 := (pw x₁).add (pj.mul (pw x₂))
  have px2 : udn128 X2 := pw x₂
  have py0 : udn128 Y0 := (pw y₀).add (pk.mul (pw y₂))
  have py1 : udn128 Y1 := (pw y₁).add (pj.mul (pw y₂))
  have py2 : udn128 Y2 := pw y₂
  have pz0 : udn128 Z0 := (pw z₀).add (pk.mul (pw z₂))
  have pz1 : udn128 Z1 := (pw z₁).add (pj.mul (pw z₂))
  have pz2 : udn128 Z2 := pw z₂
  have q := uAz8_128
    (pb.mul (((px0.add (pc.mul py0)).add (pu.mul pz0)).add
      ((pk.mul (pd.mul pz1)).add (pt.mul ((pb.mul py2).add (pg.mul pz2))))))
    (pb.mul (((px1.add (pd.mul pz0)).add ((pc.mul py1).add (pu.mul pz1))).add
      ((pj.mul (pd.mul pz1)).add (pn.mul ((pb.mul py2).add (pg.mul pz2))))))
    (pb.mul (((px2.add ((pb.mul py0).add (pg.mul pz0))).add (pd.mul pz1)).add
      (((pc.mul py2).add (pu.mul pz2)).add (pm.mul ((pb.mul py2).add (pg.mul pz2))))))
    (pb.mul py0) ((pb.mul py1).add ((pg.mul pz1).add (pd.mul pz2))) (pb.mul py2)
    (pb.mul pz0) pz1 pz2
    (E ^ 2) (L * E ^ 2) (T * E ^ 2) Q1 LR TQ1 Q2 LQ2 TQ2
    ⟨e2, ndne32 d1 (by omega), ndne32 d2 (by omega), q1n, ndne32 dlr (by omega),
      ndne32 dtq1 (by omega), q2n, ndne32 dlq2 (by omega), ndne32 dtq2 (by omega)⟩
    (by rw [d0, d1, d2, dq1, dlr, dtq1, dq2, dlq2, dtq2]; exact sep_a0_128 _ v w vp vl vw wl nw lt)
    (by
      unfold Q1 LR TQ1 Q2 LQ2 TQ2 X0 X1 X2 Y0 Y1 Y2 Z0 Z1 Z2
      rw [ll] at rel; rw [rw0, rv] at rel
      linear_combination b * (rel - d * (z₁ ^ 128 + j * z₂ ^ 128) * E ^ 2 * ll -
        (b * y₂ ^ 128 + g * z₂ ^ 128) * E ^ 2 * tt))
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := q
  simp only [bn, mul_eq_zero, false_or] at r0 r1 r2 r3 r5 r6
  simp only [r7, r8, mul_zero, zero_mul, add_zero] at r4
  simp only [bn, mul_eq_zero, false_or] at r4
  simp only [r3, r4, r5, r6, r7, r8, mul_zero, zero_mul, add_zero] at r0 r1 r2
  dsimp only [X0, X1, X2, Y0, Y1, Y2, Z0, Z1, Z2] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  simp only [r2, r5, r8, mul_zero, add_zero] at r0 r1 r3 r4 r6 r7
  exact ⟨eq_zero_of_pow_eq_zero r0, eq_zero_of_pow_eq_zero r3, eq_zero_of_pow_eq_zero r6,
    eq_zero_of_pow_eq_zero r1, eq_zero_of_pow_eq_zero r4, eq_zero_of_pow_eq_zero r7,
    eq_zero_of_pow_eq_zero r2, eq_zero_of_pow_eq_zero r5, eq_zero_of_pow_eq_zero r8⟩

-- ----------------------------------------------------------------------
-- 5. Direct wrappers: uAz7_128 (p < e+32), uAuI_128 (p = e+4), uAz7_hi_128 (s > 32, ¬16∣s)
-- ----------------------------------------------------------------------
theorem uAz7_128 [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0)
    (hi : p.natDegree < e.natDegree + 32)
    (bad4 : p.natDegree ≠ e.natDegree + 4) (bad8 : p.natDegree ≠ e.natDegree + 8)
    (bad16 : p.natDegree ≠ e.natDegree + 16)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : F[X])
    (rel : let L := linear η low5; let r := e * linear η high5 + p
      a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
      a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
      a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 = 0) :
    a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 ∧ a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, _⟩ := uASq_128 η
  let L := linear η low5; let R := e * linear η high5 + p
  have dl : L.natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  let V := e * V₀ + p; let W := e ^ 2 * W₀ + p ^ 2 - h * p * e
  let v := max 16 (p.natDegree - e.natDegree)
  let w := max 8 (2 * p.natDegree - 2 * e.natDegree)
  have dv : V.natDegree = e.natDegree + v := by
    have j := natDegree_mul en (ndne32 dv0 (by decide))
    unfold V v
    by_cases a : p.natDegree < e.natDegree + 16
    · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
    · rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]; omega
  have dw : W.natDegree = 2 * e.natDegree + w := by
    have j := natDegree_mul (pow_ne_zero 2 en) (ndne32 dw0 (by decide))
    rw [natDegree_pow] at j
    have d0 := natDegree_pow p 2
    have low := (natDegree_mul_le (p := h * p) (q := e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x : (e ^ 2 * W₀ + p ^ 2).natDegree = 2 * e.natDegree + w := by
      unfold w
      by_cases a : p.natDegree < e.natDegree + 4
      · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
      · rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]; omega
    unfold W; unfold w at *
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]; omega
  have rv : R = V + (a * L + b * T + c) * e := by unfold R V L; rw [rr]; ring
  have rw0 : R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2 := by
    unfold R W V L; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  exact uBAX_128 en dl dt dv dw dn (by unfold v; omega) (by unfold v; omega)
    (by unfold w; omega) (by unfold w; omega) (by unfold w; omega) (by unfold v w; omega)
    (by unfold v w; omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel

private def uAVr4 {K : Type} [Field K] (h w₀ w₁ w₂ w₃ : K) :=
  ((w₀ ^ 2 + h ^ 2 * w₁) ^ 2 + h ^ 6 * w₂) ^ 2 + h ^ 14 * w₃

private theorem uBUc_128 :
    uAVr4 coh32 (atIndex coW32 0) (atIndex coW32 1) (atIndex coW32 2) (atIndex coW32 3) ≠ 0 := by
  decide +kernel

private theorem uD0y_128 (h x₀ x₁ x₂ : F) :
    uAVr4 h (h * x₀) (x₀ ^ 2 + h * x₁) (x₁ ^ 2 + h * x₂) (x₂ ^ 2) = 0 := by
  unfold uAVr4
  have h1 : (h * x₀) ^ 2 + h ^ 2 * (x₀ ^ 2 + h * x₁) = h ^ 3 * x₁ := by
    rw [mul_pow, mul_add, ← add_assoc, CharTwo.add_self_eq_zero]; ring
  have h2 : (h ^ 3 * x₁) ^ 2 + h ^ 6 * (x₁ ^ 2 + h * x₂) = h ^ 7 * x₂ := by
    rw [mul_pow, ← pow_mul, show 3 * 2 = 6 by decide, mul_add, ← add_assoc, CharTwo.add_self_eq_zero]; ring
  rw [h1, h2, mul_pow, ← pow_mul, show 7 * 2 = 14 by decide, CharTwo.add_self_eq_zero]

private theorem uCb4_128 (η : BF64 →+* F) (A : F[X]) (da : A.natDegree ≤ 4) :
    0 < (linear η coW32 + A ^ 2 - C (η coh32) * A).natDegree := by
  by_contra! lo
  have step (n : ℕ) : η (atIndex coW32 n) = (A ^ 2).coeff (2 ^ n) + η coh32 * A.coeff (2 ^ n) := by
    have hi := coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0 < 2 ^ n by positivity))
    rw [coeff_sub, coeff_add, uek, coeff_C_mul] at hi
    have t := eq_sub_of_add_eq (sub_eq_zero.mp hi)
    rw [t, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have no := (map_ne_zero η).mpr uBUc_128
  simp only [uAVr4, map_add, map_mul, map_pow, step, uAry] at no
  apply no
  norm_num [coeff_eq_zero_of_natDegree_lt (da.trans_lt (show 4 < 8 by decide))]
  exact uD0y_128 _ _ _ _

private theorem uBko_128 (η : BF64 →+* F) {e p : F[X]} (he : 0 < e.natDegree)
    (dp : p.natDegree ≤ e.natDegree + 4) :
    2 * e.natDegree < (e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e).natDegree := by
  obtain ⟨A, B, bl, ef⟩ := uASy e p he
  have en : e ≠ 0 := by intro z; rw [z, natDegree_zero] at he; omega
  have da := uBCZ A B e p _ en dp bl.le ef
  have o := uCb4_128 η A da
  have nz : linear η coW32 + A ^ 2 - C (η coh32) * A ≠ 0 := by
    intro z; rw [z, natDegree_zero] at o; omega
  have h := natDegree_mul (pow_ne_zero 2 en) nz
  rw [natDegree_pow] at h
  have t : (B ^ 2 - C (η coh32) * B * e).natDegree ≤ 2 * e.natDegree := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_pow]
    exact max_le (by omega)
      (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
  have eq' : e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e =
      e ^ 2 * (linear η coW32 + A ^ 2 - C (η coh32) * A) + (B ^ 2 - C (η coh32) * B * e) := by
    rw [← ef, add_pow_char _ _ 2]; ring
  rw [eq', natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega

theorem uAuI_128 [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0)
    (lo : 16384 < max (128 * e.natDegree + 64) (128 * p.natDegree))
    (gap : p.natDegree = e.natDegree + 4)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : F[X])
    (rel : let L := linear η low5; let r := e * linear η high5 + p
      a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
      a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
      a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 = 0) :
    a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 ∧ a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, _, _, w₀, _, _, _, _, _, _, _, _, _, _, h₀, _⟩ := uASq_128 η
  let L := linear η low5; let R := e * linear η high5 + p
  have dl : L.natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  let V := e * V₀ + p; let W := e ^ 2 * W₀ + p ^ 2 - h * p * e
  have nz : V₀ ≠ 0 := by intro z; rw [z, natDegree_zero] at dv0; omega
  have dv : V.natDegree = e.natDegree + 16 := by
    have k := natDegree_mul en nz; unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
  have he : 0 < e.natDegree := by omega
  have wlo : 2 * e.natDegree < W.natDegree := by
    unfold W; rw [w₀, h₀]; exact uBko_128 η he gap.le
  have whi : W.natDegree ≤ 2 * e.natDegree + 8 := by
    have a1 : (e ^ 2 * W₀).natDegree ≤ 2 * e.natDegree + 8 :=
      natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
    have a2 : (p ^ 2).natDegree ≤ 2 * e.natDegree + 8 := by rw [natDegree_pow]; omega
    have a3 : (h * p * e).natDegree ≤ 2 * e.natDegree + 8 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold W
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le a1 a2)) a3)
  let w := W.natDegree - 2 * e.natDegree
  have dw : W.natDegree = 2 * e.natDegree + w := by unfold w; omega
  have rv : R = V + (a * L + b * T + c) * e := by unfold R V L; rw [rr]; ring
  have rw0 : R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2 := by
    unfold R W V L; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  exact uBAX_128 en dl dt dv dw dn (by decide) (by decide)
    (by unfold w; omega) (by unfold w; omega) (by unfold w; omega) (by unfold w; omega)
    (by unfold w; omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel

theorem uAz7_hi_128 [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0)
    {s : ℕ} (dp : p.natDegree = e.natDegree + s) (hs : 32 < s) (n16 : ¬ 16 ∣ s)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : F[X])
    (rel : let L := linear η low5; let r := e * linear η high5 + p
      a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
      a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
      a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 = 0) :
    a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 ∧ a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, _⟩ := uASq_128 η
  let L := linear η low5; let R := e * linear η high5 + p
  have dl : L.natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  let V := e * V₀ + p; let W := e ^ 2 * W₀ + p ^ 2 - h * p * e
  have dv : V.natDegree = e.natDegree + s := by
    have j := natDegree_mul en (ndne32 dv0 (by decide))
    unfold V; rw [natDegree_add_eq_right_of_natDegree_lt (by omega), dp]
  have dw : W.natDegree = 2 * e.natDegree + 2 * s := by
    have j := natDegree_mul (pow_ne_zero 2 en) (ndne32 dw0 (by decide))
    rw [natDegree_pow] at j
    have d0 := natDegree_pow p 2
    have low := (natDegree_mul_le (p := h * p) (q := e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x : (e ^ 2 * W₀ + p ^ 2).natDegree = 2 * e.natDegree + 2 * s := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]; omega
    unfold W; rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]; exact x
  have rv : R = V + (a * L + b * T + c) * e := by unfold R V L; rw [rr]; ring
  have rw0 : R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2 := by
    unfold R W V L; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  exact uBAX_hi_128 en dl dt dv dw hs n16 (fun _ h64 => n16 ⟨4, h64⟩) da db dd dg dh
    pa pj pk pc pu ll rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel

-- Case 8b: p = C α * L * e + p1 with 32 < s1 < 64, ¬(16 ∣ s1) (works for BOTH a+C α ≠ 0 and = 0!)
theorem uAz7_64_128 [IsAlgClosed F] (η : BF64 →+* F) {e p p1 : F[X]} (α : F) (en : e ≠ 0)
    (hp : p = C α * linear η low5 * e + p1)
    {s1 : ℕ} (dp1 : p1.natDegree = e.natDegree + s1) (hs1 : 32 < s1) (hl1 : s1 < 64) (n16 : ¬ 16 ∣ s1)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : F[X])
    (rel : let L := linear η low5; let r := e * linear η high5 + p
      a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
      a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
      a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 = 0) :
    a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 ∧ a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, _, _, _, _, _, _, ej, _⟩ := uASq_128 η
  let L := linear η low5; let R := e * linear η high5 + p
  have dl : L.natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  let a' := a + C α; let d' := d + (C α) ^ 2 * j; let g' := g + (C α) ^ 2; let u' := u + (C α) ^ 2 * k
  let V := e * V₀ + p1; let W := e ^ 2 * W₀ + p1 ^ 2 - h * p1 * e
  have da' : a'.natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [da, natDegree_C]; omega))
  have dca2 : ((C α) ^ 2).natDegree = 0 := by rw [← map_pow, natDegree_C]
  have dj : j.natDegree = 0 := by rw [ej]; exact natDegree_C _
  have dd' : d'.natDegree = 0 := by
    have : ((C α) ^ 2 * j).natDegree = 0 := Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
    exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by omega))
  have dg' : g'.natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by omega))
  have pa' : udn128 a' := pa.add (u34_128 α)
  have hca2 : udn128 ((C α) ^ 2) := by rw [pow_two]; exact (u34_128 α).mul (u34_128 α)
  have pu' : udn128 u' := pu.add (hca2.mul pk)
  have dv : V.natDegree = e.natDegree + s1 := by
    have j0 := natDegree_mul en (ndne32 dv0 (by decide))
    unfold V; rw [natDegree_add_eq_right_of_natDegree_lt (by omega), dp1]
  have dw : W.natDegree = 2 * e.natDegree + 2 * s1 := by
    have j0 := natDegree_mul (pow_ne_zero 2 en) (ndne32 dw0 (by decide))
    rw [natDegree_pow] at j0
    have d0 := natDegree_pow p1 2
    have low := (natDegree_mul_le (p := h * p1) (q := e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x : (e ^ 2 * W₀ + p1 ^ 2).natDegree = 2 * e.natDegree + 2 * s1 := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]; omega
    unfold W; rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]; exact x
  have rv : R = V + (a' * L + b * T + c) * e := by
    unfold R V L a'; rw [hp, rr]; ring
  have rw0 : R ^ 2 = W + h * (V * e) + (d' * L + g' * T + u') * e ^ 2 := by
    unfold R W V L d' g' u'
    rw [hp, add_pow_char _ _ 2, add_pow_char _ _ 2, mul_pow, mul_pow, mul_pow, ss, ll]
    ring
  exact uBAX_hi_128 en dl dt dv dw hs1 n16 (fun _ h64 => by omega) da' db dd' dg' dh
    pa' pj pk pc pu' ll rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel

-- ----------------------------------------------------------------------
-- 6. s = 128 shift invariance + 9e/9f direct theorem uAz7_128_Q
-- ----------------------------------------------------------------------
theorem indep128_shift [IsAlgClosed F] {e r1 L : F[X]} (α : F)
    (ind : ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : F[X],
      a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r1 * e + c₀ ^ 128 * r1 ^ 2 +
      a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r1 * e + c₁ ^ 128 * L * r1 ^ 2 +
      a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r1 * e + c₂ ^ 128 * L ^ 2 * r1 ^ 2 = 0 →
      a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 ∧ a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0) :
    let r := r1 + C α * Polynomial.X ^ 128 * e
    ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : F[X],
      a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
      a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
      a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 = 0 →
      a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 ∧ a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq α (n := 128) (by decide)
  let t : F[X] := C β * Polynomial.X
  have ht : t ^ 128 = C α * Polynomial.X ^ 128 := by
    unfold t; rw [mul_pow, ← map_pow, hβ]
  intro r a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel
  have h128 (u v w : F[X]) : (u + v * t + w * t ^ 2) ^ 128 = u ^ 128 + v ^ 128 * t ^ 128 + w ^ 128 * (t ^ 128) ^ 2 := by
    have hp2 : (t ^ 2) ^ 128 = (t ^ 128) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [show (128 : ℕ) = 2 ^ 7 by decide, add_pow_char_pow _ _ 2, add_pow_char_pow _ _ 2,
      show (2 : ℕ) ^ 7 = 128 by decide, mul_pow v t, mul_pow w (t ^ 2), hp2]
  have rel' : (a₀ + b₀ * t + c₀ * t ^ 2) ^ 128 * e ^ 2 + b₀ ^ 128 * r1 * e + c₀ ^ 128 * r1 ^ 2 +
      (a₁ + b₁ * t + c₁ * t ^ 2) ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r1 * e + c₁ ^ 128 * L * r1 ^ 2 +
      (a₂ + b₂ * t + c₂ * t ^ 2) ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r1 * e + c₂ ^ 128 * L ^ 2 * r1 ^ 2 = 0 := by
    rw [h128, h128, h128, ht]
    have rr : r = r1 + C α * Polynomial.X ^ 128 * e := rfl
    have rr2 : r ^ 2 = r1 ^ 2 + (C α * Polynomial.X ^ 128) ^ 2 * e ^ 2 := by
      rw [rr, add_pow_char _ _ 2, mul_pow]
    rw [rr, rr2] at rel; linear_combination rel
  obtain ⟨h0, rfl, rfl, h1, rfl, rfl, h2, rfl, rfl⟩ := ind _ _ _ _ _ _ _ _ _ rel'
  simp only [zero_mul, add_zero] at h0 h1 h2
  exact ⟨h0, rfl, rfl, h1, rfl, rfl, h2, rfl, rfl⟩

private theorem ab_nondeg_32 : coa32 * cor132 + cob32 * cor032 ≠ 0 := by decide +kernel
private theorem Va4_nz_32 : atIndex coV32 4 * cor032 + coa32 * atIndex coR032 4 ≠ 0 := by decide +kernel
private theorem Vb4_nz_32 : atIndex coV32 4 * cor132 + cob32 * atIndex coR032 4 ≠ 0 := by decide +kernel
private theorem dpp_a0_nz_32 : cod32 * cor032 ^ 2 + coa32 ^ 2 * cord32 ≠ 0 := by decide +kernel
private theorem Vv3_nz_32 : atIndex coV32 3 * atIndex coR032 4 + atIndex coV32 4 * atIndex coR032 3 ≠ 0 := by decide +kernel

-- Case 9e & 9f: p = C α * linear η coc32 * e + Q with Q = e + s', (33 ≤ s' ≤ 63 ∧ ¬16∣s') ∨ (9 ≤ s' ≤ 31 ∧ ¬4∣s')
theorem uAz7_128_Q [IsAlgClosed F] (η : BF64 →+* F) {e p Q : F[X]} (α : F) (en : e ≠ 0)
    (hp : p = C α * linear η coc32 * e + Q)
    {s' : ℕ} (dq : Q.natDegree = e.natDegree + s')
    (hcase : (32 < s' ∧ s' < 64 ∧ ¬ 16 ∣ s') ∨ (8 < s' ∧ s' < 32 ∧ ¬ 4 ∣ s'))
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : F[X])
    (rel : let L := linear η low5; let r := e * linear η high5 + p
      a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
      a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
      a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 = 0) :
    a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 ∧ a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, eT, eV, eW, eN, ea, eb, ej, ek, em, en0, ec, ed, eg, eh, eu, et⟩ := uASq_128 η
  let L := linear η low5; let R := e * linear η high5 + p
  have dl : L.natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  have top_id : linear η coc32 = linear η coR032 + C (η cor032) * L + C (η cor132) * T + Polynomial.X ^ 128 := by
    let σ : BF64 →+* F[X] := C.comp η
    change ucw.leval σ coc32 Polynomial.X = _
    rw [rowTop32, ucw.lplus, ucw.lplus, ucw.lplus, ucw.lscale, ucw.lscale, ucw.lshift]
    simp [L, eT, linear, ucw.leval, σ]
  have r2_id : (linear η coc32) ^ 2 = linear η coWR32 + C (η corh32) * V₀ +
      C (η cord32) * L + C (η corg32) * T + (linear η coru32) ^ 128 := by
    let σ : BF64 →+* F[X] := C.comp η
    change (ucw.leval σ coc32 Polynomial.X) ^ 2 = _
    rw [← ucw.lsq, rowR232, ucw.lplus, ucw.lplus, ucw.lplus, ucw.lplus,
      ucw.lscale, ucw.lscale, ucw.lscale, ucw.lshift]
    simp [L, eT, eV, linear, σ]
  let a' := a + C α * C (η cor032)
  let b' := b + C α * C (η cor132)
  let c' := c + C α * Polynomial.X ^ 128
  let d' := d + (C α) ^ 2 * C (η cord32)
  let g' := g + (C α) ^ 2 * C (η corg32)
  let u' := u + (C α) ^ 2 * (linear η coru32) ^ 128
  let V0' := V₀ + C α * linear η coR032
  let V := e * V0' + Q
  let W := e ^ 2 * (W₀ + (C α) ^ 2 * linear η coWR32 + (C α) ^ 2 * C (η corh32) * V₀ -
    h * C α * linear η coR032) + Q ^ 2 - h * Q * e
  have da' : a'.natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [da, ← map_mul, natDegree_C]; omega))
  have db' : b'.natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [db, ← map_mul, natDegree_C]; omega))
  have dd' : d'.natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [dd, ← map_pow, ← map_mul, natDegree_C]; omega))
  have dg' : g'.natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw [dg, ← map_pow, ← map_mul, natDegree_C]; omega))
  have pa' : udn128 a' := pa.add ((u34_128 α).mul (u34_128 _))
  have pb' : udn128 b' := pb.add ((u34_128 α).mul (u34_128 _))
  have pc' : udn128 c' := pc.add ((u34_128 α).mul ⟨Polynomial.X, rfl⟩)
  have hca2 : udn128 ((C α) ^ 2) := by rw [pow_two]; exact (u34_128 α).mul (u34_128 α)
  have pd' : udn128 d' := pd.add (hca2.mul (u34_128 _))
  have pg' : udn128 g' := pg.add (hca2.mul (u34_128 _))
  have pu' : udn128 u' := pu.add (hca2.mul ⟨_, rfl⟩)
  have dR0 : (linear η coR032).natDegree ≤ 16 := ujC η coR032 4 (by decide)
  have dV0' : V0'.natDegree ≤ 16 := (natDegree_add_le _ _).trans (max_le dv0.le ((natDegree_C_mul_le _ _).trans dR0))
  have dWR : (linear η coWR32).natDegree ≤ 8 := ujC η coWR32 3 (by decide)
  have dW0' : (W₀ + (C α) ^ 2 * linear η coWR32 + (C α) ^ 2 * C (η corh32) * V₀ -
      h * C α * linear η coR032).natDegree ≤ 16 := by
    have h1 : ((C α) ^ 2 * linear η coWR32).natDegree ≤ 8 := by rw [← map_pow]; exact (natDegree_C_mul_le _ _).trans dWR
    have h2 : ((C α) ^ 2 * C (η corh32) * V₀).natDegree ≤ 16 := by
      rw [← map_pow, ← map_mul]; exact (natDegree_C_mul_le _ _).trans dv0.le
    have h3 : (h * C α * linear η coR032).natDegree ≤ 16 := by
      rw [eh, ← map_mul]; exact (natDegree_C_mul_le _ _).trans dR0
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) h2)) h3)
  have rv : R = V + (a' * L + b' * T + c') * e := by
    unfold R V V0' a' b' c' L; rw [hp, rr, top_id]; ring
  have rw0 : R ^ 2 = W + h * (V * e) + (d' * L + g' * T + u') * e ^ 2 := by
    unfold R W V V0' d' g' u' L
    rw [hp, add_pow_char _ _ 2, add_pow_char _ _ 2, mul_pow, mul_pow, mul_pow, ss, r2_id]; ring
  have dw : W.natDegree = 2 * e.natDegree + 2 * s' := by
    have h1 : (e ^ 2 * (W₀ + (C α) ^ 2 * linear η coWR32 + (C α) ^ 2 * C (η corh32) * V₀ -
        h * C α * linear η coR032)).natDegree ≤ 2 * e.natDegree + 16 :=
      natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
    have h2 : (Q ^ 2).natDegree = 2 * e.natDegree + 2 * s' := by rw [natDegree_pow, dq]; omega
    have h3 : (h * Q * e).natDegree ≤ 2 * e.natDegree + s' :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    have hs8 : 8 < s' := by rcases hcase with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    have s1 : (e ^ 2 * (W₀ + (C α) ^ 2 * linear η coWR32 + (C α) ^ 2 * C (η corh32) * V₀ -
        h * C α * linear η coR032) + Q ^ 2).natDegree = 2 * e.natDegree + 2 * s' :=
      (natDegree_add_eq_right_of_natDegree_lt (by omega)).trans h2
    unfold W; exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans s1
  rcases hcase with ⟨hs, hl, n16⟩ | ⟨hs, hl, n4⟩
  · have dv : V.natDegree = e.natDegree + s' := by
      have l : (e * V0').natDegree ≤ e.natDegree + 16 := natDegree_mul_le.trans (by omega)
      unfold V; rw [natDegree_add_eq_right_of_natDegree_lt (by omega), dq]
    exact uBAX_hi_128 en dl dt dv dw hs n16 (fun _ h64 => by omega) da' db' dd' dg' dh
      pa' pj pk pc' pu' ll rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel
  · -- 9 ≤ s' ≤ 31, ¬ 4 ∣ s'
    have n16 : ¬ 16 ∣ s' := fun ⟨k, hk⟩ => n4 ⟨4 * k, by omega⟩
    -- Determine v := V.natDegree - e.natDegree
    have coeff16 : V0'.coeff 16 = η (atIndex coV32 4) + α * η (atIndex coR032 4) := by
      unfold V0'; rw [eV, coeff_add, coeff_C_mul, show (16 : ℕ) = 2 ^ 4 by decide, uek, uek]
    have ab_nz : a' ≠ 0 ∨ b' ≠ 0 := by
      by_contra hboth; push_neg at hboth
      rcases hboth with ⟨ha0, hb0⟩
      have ha' : η coa32 + α * η cor032 = 0 := by
        have := congrArg (fun p : F[X] => p.coeff 0) ha0
        simp [a', ea] at this; exact this
      have hb' : η cob32 + α * η cor132 = 0 := by
        have := congrArg (fun p : F[X] => p.coeff 0) hb0
        simp [b', eb] at this; exact this
      apply (map_ne_zero η).mpr ab_nondeg_32
      rw [map_add, map_mul, map_mul, ← CharTwo.sub_eq_add]
      linear_combination η cor132 * ha' - η cor032 * hb'
    by_cases ha0 : a' = 0
    · have bn' : b' ≠ 0 := by rcases ab_nz with h | h; exact (h ha0).elim; exact h
      have ha' : η coa32 + α * η cor032 = 0 := by
        have := congrArg (fun p : F[X] => p.coeff 0) ha0
        simp [a', ea] at this; exact this
      have dnz' : d' ≠ 0 := by
        intro hd0
        have hd' : η cod32 + α ^ 2 * η cord32 = 0 := by
          have := congrArg (fun p : F[X] => p.coeff 0) hd0
          simp [d', ed, ← map_pow] at this; exact this
        apply (map_ne_zero η).mpr dpp_a0_nz_32
        rw [map_add, map_mul, map_mul, map_pow, map_pow, ← CharTwo.sub_eq_add]
        have hsq : (η coa32 + α * η cor032) ^ 2 = 0 := by rw [ha']; ring
        rw [add_pow_char _ _ 2, mul_pow] at hsq
        linear_combination (η cor032) ^ 2 * hd' - η cord32 * hsq
      have c16 : V0'.coeff 16 ≠ 0 := by
        rw [coeff16]; intro hz
        apply (map_ne_zero η).mpr Va4_nz_32
        rw [map_add, map_mul, map_mul, ← CharTwo.sub_eq_add]
        linear_combination η cor032 * hz - η (atIndex coR032 4) * ha'
      have dV016 : V0'.natDegree = 16 := le_antisymm dV0' (le_natDegree_of_ne_zero c16)
      let v := max 16 s'
      have dv : V.natDegree = e.natDegree + v := by
        have h1 : (e * V0').natDegree = e.natDegree + 16 := by
          rw [natDegree_mul en (ndne32 dV016 (by decide)), dV016]
        unfold V v
        by_cases hlt : s' < 16
        · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
        · have hne : s' ≠ 16 := fun h => n16 ⟨1, h⟩
          rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]; omega
      have rv0 : R = V + (b' * T + c') * e := by rw [rv, ha0, zero_mul, zero_add]
      exact uBAw_a0_128 en dl dt dv dw dn (by unfold v; omega) (by unfold v; omega)
        (by unfold v; omega) (by omega) (by omega) (by unfold v; omega) bn' dnz'
        db' dd' dg' dh pb' pj pk pm pn pc' pd' pg' ph pu' pt ll tt rv0 rw0
        a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel
    · by_cases hb0 : b' = 0
      · have hb' : η cob32 + α * η cor132 = 0 := by
          have := congrArg (fun p : F[X] => p.coeff 0) hb0
          simp [b', eb] at this; exact this
        have c16 : V0'.coeff 16 ≠ 0 := by
          rw [coeff16]; intro hz
          apply (map_ne_zero η).mpr Vb4_nz_32
          rw [map_add, map_mul, map_mul, ← CharTwo.sub_eq_add]
          linear_combination η cor132 * hz - η (atIndex coR032 4) * hb'
        have dV016 : V0'.natDegree = 16 := le_antisymm dV0' (le_natDegree_of_ne_zero c16)
        let v := max 16 s'
        have dv : V.natDegree = e.natDegree + v := by
          have h1 : (e * V0').natDegree = e.natDegree + 16 := by
            rw [natDegree_mul en (ndne32 dV016 (by decide)), dV016]
          unfold V v
          by_cases hlt : s' < 16
          · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
          · have hne : s' ≠ 16 := fun h => n16 ⟨1, h⟩
            rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]; omega
        have rv0 : R = V + (a' * L + c') * e := by rw [rv, hb0, zero_mul, add_zero]
        exact uBAw_b0_128 en dl dt dv dw dn (by unfold v; omega) (by unfold v; omega)
          (by unfold v; omega) (by omega) (by omega) (by unfold v; omega) ha0
          da' dd' dg' dh pa' pj pk pm pn pc' pd' pg' ph pu' pt ll tt rv0 rw0
          a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel
      · -- Both a' != 0 and b' != 0: use uBAw_128!
        by_cases c16 : V0'.coeff 16 = 0
        · -- Deg of V0' <= 8, so V = e * V0' + Q has deg = e + s' (since s' >= 9 > 8)!
          have dV08 : V0'.natDegree ≤ 8 := by
            apply natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
            by_cases hk16 : k = 16
            · rw [hk16]; exact c16
            · by_cases hk17 : 16 < k
              · exact coeff_eq_zero_of_natDegree_lt (dV0'.trans_lt hk17)
              · -- 9 <= k <= 15: both linear η coV32 and linear η coR032 are Sparse (only powers of 2)!
                unfold V0'; rw [eV, coeff_add, coeff_C_mul]
                have hk_not_pow : ∀ i : ℕ, 2 ^ i ≠ k := by
                  intro i hi
                  have hi4 : i ≤ 4 := by
                    by_contra h4; push_neg at h4
                    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h4; omega
                  interval_cases i <;> omega
                have sp1 : (linear η coV32).coeff k = 0 := by
                  by_contra h; obtain ⟨i, hi⟩ := ueW η coV32 k (by omega) h; exact hk_not_pow i hi.symm
                have sp2 : (linear η coR032).coeff k = 0 := by
                  by_contra h; obtain ⟨i, hi⟩ := ueW η coR032 k (by omega) h; exact hk_not_pow i hi.symm
                rw [sp1, sp2, mul_zero, add_zero]
          have dv : V.natDegree = e.natDegree + s' := by
            have l : (e * V0').natDegree ≤ e.natDegree + 8 := natDegree_mul_le.trans (by omega)
            unfold V; rw [natDegree_add_eq_right_of_natDegree_lt (by omega), dq]
          have vn := ndne32 dv (by omega)
          have wn := ndne32 dw (by omega)
          exact uBAw_128 en dl dt (v := 2 * e.natDegree + s') (w := 2 * e.natDegree + 2 * s')
            (by omega) dw dn vn wn (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            ha0 hb0 da' db' dd' dg' dh pa' pb' pj pk pm pn pc' pd' pg' ph pu' pt
            ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel
        · have dV016 : V0'.natDegree = 16 := le_antisymm dV0' (le_natDegree_of_ne_zero c16)
          let v := max 16 s'
          have dv : V.natDegree = e.natDegree + v := by
            have h1 : (e * V0').natDegree = e.natDegree + 16 := by
              rw [natDegree_mul en (ndne32 dV016 (by decide)), dV016]
            unfold V v
            by_cases hlt : s' < 16
            · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
            · have hne : s' ≠ 16 := fun h => n16 ⟨1, h⟩
              rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]; omega
          have vn := ndne32 dv (by unfold v; omega)
          have wn := ndne32 dw (by omega)
          exact uBAw_128 en dl dt (v := 2 * e.natDegree + v) (w := 2 * e.natDegree + 2 * s')
            (by unfold v; omega) dw dn vn wn (by unfold v; omega) (by unfold v; omega)
            (by omega) (by omega) (by omega) (by unfold v; omega) (by unfold v; omega)
            (by unfold v; omega) (by unfold v; omega) (by omega)
            ha0 hb0 da' db' dd' dg' dh pa' pb' pj pk pm pn pc' pd' pg' ph pu' pt
            ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel

-- ----------------------------------------------------------------------
-- 7. p = e + 8 (y = 4*z + 1024): uAz6_128, uBkm_128, low8_128, uDPm_128
-- ----------------------------------------------------------------------
private def Free128 (p q r s u v w z : F[X]) : Prop :=
  ∀ ⦃a b c d e f g h : F[X]⦄,
    udn128 a → udn128 b → udn128 c → udn128 d → udn128 e → udn128 f → udn128 g → udn128 h →
    a * p + b * q + c * r + d * s + e * u + f * v + g * w + h * z = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0

private theorem baseFree128 {p q r s u v w z : F[X]} {k t : ℕ}
    (pn : p ≠ 0) (dp : p.natDegree = k) (dq : q.natDegree = k + 64)
    (dr : r.natDegree = k + 32) (ds : s.natDegree = k + t)
    (du : u.natDegree = k + 96) (dv : v.natDegree = k + 64 + t)
    (dw : w.natDegree = k + 32 + t) (dz : z.natDegree = k + 96 + t)
    (tp : 0 < t) (tl : t < 32) : Free128 p q r s u v w z := by
  intro a b c d e f g h pa pb pc pd pe pf pg ph he
  obtain ⟨a, rfl⟩ := pa; obtain ⟨b, rfl⟩ := pb; obtain ⟨c, rfl⟩ := pc; obtain ⟨d, rfl⟩ := pd
  obtain ⟨e, rfl⟩ := pe; obtain ⟨f, rfl⟩ := pf; obtain ⟨g, rfl⟩ := pg; obtain ⟨h, rfl⟩ := ph
  let m := if t = 1 then 2 else 1
  have mm : m ≠ t ∧ 0 < m ∧ m < 32 := by unfold m; split <;> omega
  have nz {A : F[X]} {n : ℕ} (bd : A.natDegree = n) (pos : 0 < n) : A ≠ 0 := by
    intro x; rw [x, natDegree_zero] at bd; omega
  have sep : Function.Injective (fun j : Fin 9 =>
      ![p.natDegree, q.natDegree, r.natDegree, s.natDegree, u.natDegree, v.natDegree,
        w.natDegree, z.natDegree, ((Polynomial.X : F[X]) ^ (k + m)).natDegree] j % 128) := by
    rw [dp, dq, dr, ds, du, dv, dw, dz, natDegree_X_pow]
    let T : Fin 9 → ℕ := ![0, 64, 32, t, 96, 64 + t, 32 + t, 96 + t, m]
    have ih : Function.Injective T := by intro x y; fin_cases x <;> fin_cases y <;> simp [T] <;> omega
    have bd (x : Fin 9) : T x < 128 := by fin_cases x <;> simp [T] <;> omega
    have eq : ![k, k + 64, k + 32, k + t, k + 96, k + 64 + t, k + 32 + t, k + 96 + t, k + m] =
        fun j => k + T j := by funext j; fin_cases j <;> simp [T, add_assoc]
    intro i j h; rw [eq] at h; change (k + T i) % 128 = (k + T j) % 128 at h
    have := bd i; have := bd j; apply ih; omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    indep9_128 a b c d e f g h 0 p q r s u v w z _
      ⟨pn, nz dq (by omega), nz dr (by omega), nz ds (by omega),
        nz du (by omega), nz dv (by omega), nz dw (by omega), nz dz (by omega),
        pow_ne_zero _ X_ne_zero⟩ sep (by simp [he])
  simp

private theorem gram31_128 {A M E L T a D j : F[X]} {v : ℕ} (en : E ≠ 0)
    (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dA : A.natDegree = E.natDegree + 32) (dM : M.natDegree = 2 * E.natDegree + v)
    (da : a.natDegree = 0) (dD : D.natDegree = 0) (dj : j.natDegree = 0)
    (vp : 0 < v) (vl : v < 32) :
    Free128 (E ^ 3) (L * E ^ 3) (A * E ^ 2) (M * E)
      (L * A * E ^ 2 + a * T * E ^ 3) (L * M * E + D * T * E ^ 3) (A * M - a * D * T * E ^ 3)
      (L * (A * M) + a * T * M * E + D * T * A * E ^ 2 + a * D * L * T * E ^ 3 - a * D * j * T * E ^ 3) := by
  have nz {B : F[X]} {n : ℕ} (bd : B.natDegree = n) (pos : 0 < n) : B ≠ 0 := by
    intro x; rw [x, natDegree_zero] at bd; omega
  have ln := nz dl (by decide); have an := nz dA (by omega); have mn := nz dM (by omega)
  have e2 := pow_ne_zero 2 en; have e3 := pow_ne_zero 3 en
  have f2 := natDegree_pow E 2; have f3 := natDegree_pow E 3
  have am := natDegree_mul an mn; have amn := mul_ne_zero an mn
  have d0 : (E ^ 3).natDegree = 3 * E.natDegree := f3
  have d1 : (L * E ^ 3).natDegree = 3 * E.natDegree + 64 := by rw [natDegree_mul ln e3, dl, f3]; omega
  have d2 : (A * E ^ 2).natDegree = 3 * E.natDegree + 32 := by rw [natDegree_mul an e2, dA, f2]; omega
  have d3 : (M * E).natDegree = 3 * E.natDegree + v := by rw [natDegree_mul mn en, dM]; omega
  have d4 : (L * A * E ^ 2 + a * T * E ^ 3).natDegree = 3 * E.natDegree + 96 := by
    have h1 : (L * A * E ^ 2).natDegree = 3 * E.natDegree + 96 := by
      rw [natDegree_mul (mul_ne_zero ln an) e2, natDegree_mul ln an, dl, dA, f2]; omega
    have h2 : (a * T * E ^ 3).natDegree ≤ 3 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have d5 : (L * M * E + D * T * E ^ 3).natDegree = 3 * E.natDegree + 64 + v := by
    have h1 : (L * M * E).natDegree = 3 * E.natDegree + 64 + v := by
      rw [natDegree_mul (mul_ne_zero ln mn) en, natDegree_mul ln mn, dl, dM]; omega
    have h2 : (D * T * E ^ 3).natDegree ≤ 3 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1
  have d6 : (A * M - a * D * T * E ^ 3).natDegree = 3 * E.natDegree + 32 + v := by
    have h1 : (A * M).natDegree = 3 * E.natDegree + 32 + v := by omega
    have h2 : (a * D * T * E ^ 3).natDegree ≤ 3 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans (by omega))
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h1
  have d7 : (L * (A * M) + a * T * M * E + D * T * A * E ^ 2 + a * D * L * T * E ^ 3 -
      a * D * j * T * E ^ 3).natDegree = 3 * E.natDegree + 96 + v := by
    have h0 : (L * (A * M)).natDegree = 3 * E.natDegree + 96 + v := by rw [natDegree_mul ln amn, dl, am]; omega
    have h1 : (a * T * M * E).natDegree ≤ 3 * E.natDegree + 32 + v :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans (by omega))
    have h2 : (D * T * A * E ^ 2).natDegree ≤ 3 * E.natDegree + 64 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans (by omega))
    have h3 : (a * D * L * T * E ^ 3).natDegree ≤ 3 * E.natDegree + 96 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl)) le_rfl).trans (by omega))
    have h4 : (a * D * j * T * E ^ 3).natDegree ≤ 3 * E.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl)) le_rfl).trans (by omega))
    have a1 := natDegree_add_eq_left_of_natDegree_lt (show (a * T * M * E).natDegree < (L * (A * M)).natDegree by omega)
    have a2 := natDegree_add_eq_left_of_natDegree_lt (show (D * T * A * E ^ 2).natDegree < (L * (A * M) + a * T * M * E).natDegree by omega)
    have a3 := natDegree_add_eq_left_of_natDegree_lt (show (a * D * L * T * E ^ 3).natDegree < (L * (A * M) + a * T * M * E + D * T * A * E ^ 2).natDegree by omega)
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]; omega
  exact baseFree128 e3 d0 d1 d2 d3 d4 d5 d6 d7 vp vl

private def uAoA_128 (E L P Q : F[X]) : Prop :=
  ∀ ⦃x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : F[X]⦄,
    udn128 x₀ → udn128 x₁ → udn128 x₂ → udn128 x₃ →
    udn128 y₀ → udn128 y₁ → udn128 y₂ → udn128 y₃ →
    (x₀ + y₀ * L) * E ^ 3 + (x₁ + y₁ * L) * P * E ^ 2 + (x₂ + y₂ * L) * Q * E + (x₃ + y₃ * L) * P * Q = 0 →
    x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ y₀ = 0 ∧ y₁ = 0 ∧ y₂ = 0 ∧ y₃ = 0

private theorem uCbu_128 {A M E L T a D j k : F[X]} {v : ℕ} (en : E ≠ 0)
    (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dA : A.natDegree = E.natDegree + 32) (dM : M.natDegree = 2 * E.natDegree + v)
    (da : a.natDegree = 0) (dD : D.natDegree = 0) (dj : j.natDegree = 0)
    (vp : 0 < v) (vl : v < 32) (pa : udn128 a) (pD : udn128 D) (pj : udn128 j) (pk : udn128 k)
    (ll : L ^ 2 = T + j * L + k) : uAoA_128 E L (A + a * L * E) (M + D * L * E ^ 2) := by
  intro x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ he
  have gram := gram31_128 en dl dt dA dM da dD dj vp vl
  have aq := pa.mul q₃; have dq := pD.mul q₃; have ad := pa.mul pD
  have z := (((pa.mul q₁).add (pD.mul q₂)).add (ad.mul p₃)).add ((ad.mul pj).mul q₃)
  have w := (((pa.mul p₁).add (pD.mul p₂)).add q₀).add ((ad.mul pk).mul q₃)
  have ans := gram (p₀.add (z.mul pk)) (w.add (z.mul pj))
    (p₁.add (dq.mul pk)) (p₂.add (aq.mul pk))
    ((q₁.add (pD.mul p₃)).add (dq.mul pj))
    ((q₂.add (pa.mul p₃)).add (aq.mul pj))
    p₃ q₃ (by
      linear_combination he - ((a * y₁ + D * y₂ + a * D * x₃ + a * D * j * y₃) * E ^ 3 +
        y₃ * (a * M * E + D * A * E ^ 2 + a * D * L * E ^ 3)) * ll)
  obtain ⟨z0, z1, z2, z3, z4, z5, rfl, rfl⟩ := ans
  simp only [mul_zero, zero_mul, add_zero] at z2 z3 z4 z5
  simp only [z2, z3, z4, z5, mul_zero, zero_mul, add_zero, zero_add] at z0 z1
  exact ⟨z0, z2, z3, rfl, z1, z4, z5, rfl⟩

private theorem uDjW_128 {E L P Q R b c g u : F[X]}
    (nst : uAoA_128 E L P Q) (bn : b ≠ 0) (pb : udn128 b) (pc : udn128 c)
    (pg : udn128 g) (pu : udn128 u)
    (eqP : P = R - c * E) (eqQ : Q = b * R ^ 2 - g * R * E + (g * c - b * u) * E ^ 2) :
    ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : F[X],
      a₀ ^ 128 * E ^ 3 + a₁ ^ 128 * R * E ^ 2 + a₂ ^ 128 * R ^ 2 * E + a₃ ^ 128 * R ^ 3 +
        b₀ ^ 128 * L * E ^ 3 + b₁ ^ 128 * L * R * E ^ 2 + b₂ ^ 128 * L * R ^ 2 * E + b₃ ^ 128 * L * R ^ 3 = 0 →
      a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 := by
  intro a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ he
  let x₀ := a₀ ^ 128; let x₁ := a₁ ^ 128; let x₂ := a₂ ^ 128; let x₃ := a₃ ^ 128
  let y₀ := b₀ ^ 128; let y₁ := b₁ ^ 128; let y₂ := b₂ ^ 128; let y₃ := b₃ ^ 128
  have src : (x₀ + y₀ * L) * E ^ 3 + (x₁ + y₁ * L) * R * E ^ 2 +
      (x₂ + y₂ * L) * R ^ 2 * E + (x₃ + y₃ * L) * R ^ 3 = 0 := by
    unfold x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃; linear_combination he
  clear he
  have pw (x : F[X]) : udn128 (x ^ 128) := ⟨_, rfl⟩
  have mx := (pg.mul pc).sub (pb.mul pu)
  have gb := pg.add (pc.mul pb)
  have ms := mx.add (pc.mul pg)
  have bb := pb.mul pb
  have f₃ : udn128 (b * x₃) := pb.mul (pw _)
  have f₂ : udn128 (b * x₂ + (g + c * b) * x₃) := (pb.mul (pw _)).add (gb.mul (pw _))
  have f₁ := ((bb.mul (pw a₁)).add (pg.mul f₂)).sub (ms.mul f₃)
  have f₀ := (((bb.mul (pw a₀)).add (pc.mul f₁)).sub (mx.mul f₂)).add ((pc.mul mx).mul f₃)
  have g₃ : udn128 (b * y₃) := pb.mul (pw _)
  have g₂ : udn128 (b * y₂ + (g + c * b) * y₃) := (pb.mul (pw _)).add (gb.mul (pw _))
  have g₁ := ((bb.mul (pw b₁)).add (pg.mul g₂)).sub (ms.mul g₃)
  have g₀ := (((bb.mul (pw b₀)).add (pc.mul g₁)).sub (mx.mul g₂)).add ((pc.mul mx).mul g₃)
  have resp := nst f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ (by
    rw [eqP, eqQ]
    change (a₀ ^ 128 + b₀ ^ 128 * L) * E ^ 3 + (a₁ ^ 128 + b₁ ^ 128 * L) * R * E ^ 2 +
      (x₂ + y₂ * L) * R ^ 2 * E + (x₃ + y₃ * L) * R ^ 3 = 0 at src
    linear_combination b * b * src)
  obtain ⟨A0, A1, A2, A3, B0, B1, B2, B3⟩ := resp
  simp only [x₂, x₃, y₂, y₃, bn, mul_eq_zero, or_false, false_or, pow_eq_zero_iff (by decide : 128 ≠ 0)] at A3 B3
  simp only [x₂, x₃, y₂, y₃, A3, B3, zero_pow (by decide : 128 ≠ 0), mul_zero, add_zero, bn,
    mul_eq_zero, false_or, pow_eq_zero_iff (by decide : 128 ≠ 0)] at A2 B2
  simp only [x₂, x₃, y₂, y₃, A2, A3, B2, B3, zero_pow (by decide : 128 ≠ 0), mul_zero, add_zero, sub_zero, bn,
    mul_eq_zero, false_or, pow_eq_zero_iff (by decide : 128 ≠ 0)] at A1 B1
  simp only [x₂, x₃, y₂, y₃, A1, A2, A3, B1, B2, B3, zero_pow (by decide : 128 ≠ 0), mul_zero, add_zero, sub_zero, bn,
    mul_eq_zero, false_or, pow_eq_zero_iff (by decide : 128 ≠ 0)] at A0 B0
  exact ⟨A0, A1, A2, A3, B0, B1, B2, B3⟩

private theorem uAz6_128 {E L T R V W a b c d g h u j k : F[X]} {v : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dv : V.natDegree = E.natDegree + v) (dw : W.natDegree ≤ 2 * E.natDegree)
    (vp : 0 < v) (vl : v < 32) (bn : b ≠ 0) (Dn : b * h - g ≠ 0)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dd : d.natDegree = 0) (dg : g.natDegree = 0)
    (dh : h.natDegree = 0) (dj : j.natDegree = 0)
    (pa : udn128 a) (pb : udn128 b) (pj : udn128 j) (pk : udn128 k)
    (pc : udn128 c) (pd : udn128 d) (pg : udn128 g) (ph : udn128 h) (pu : udn128 u)
    (ll : L ^ 2 = T + j * L + k)
    (rv : R = V + (a * L + b * T + c) * E)
    (rw0 : R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2) :
    ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : F[X],
      a₀ ^ 128 * E ^ 3 + a₁ ^ 128 * R * E ^ 2 + a₂ ^ 128 * R ^ 2 * E + a₃ ^ 128 * R ^ 3 +
        b₀ ^ 128 * L * E ^ 3 + b₁ ^ 128 * L * R * E ^ 2 + b₂ ^ 128 * L * R ^ 2 * E + b₃ ^ 128 * L * R ^ 3 = 0 →
      a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 := by
  let A := V + b * T * E; let M := (b * h - g) * V * E + b * W; let D := b * d - g * a
  have nd {p q : F[X]} (dp : p.natDegree = 0) (dq : q.natDegree = 0) : (p * q).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
  have sub {p q : F[X]} (dp : p.natDegree = 0) (dq : q.natDegree = 0) : (p - q).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
  have nD : D.natDegree = 0 := sub (nd db dd) (nd dg da)
  have tn := ndne32 dt (by decide); have vn := ndne32 dv (by omega)
  have dA : A.natDegree = E.natDegree + 32 := by
    have t := natDegree_mul (mul_ne_zero bn tn) en
    rw [natDegree_mul bn tn] at t; unfold A
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]; omega
  have dM : M.natDegree = 2 * E.natDegree + v := by
    have t := natDegree_mul (mul_ne_zero Dn vn) en
    rw [natDegree_mul Dn vn, sub (nd db dh) dg] at t
    have u0 := natDegree_mul_le (p := b) (q := W); unfold M
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
  have base := uCbu_128 en dl dt dA dM da nD dj vp vl pa
    ((pb.mul pd).sub (pg.mul pa)) pj pk ll
  apply uDjW_128 base bn pb pc pg pu
  · unfold A; rw [rv]; ring
  · unfold M D; rw [rw0, rv]; ring

private def at8 (n : ℕ) : BF64 :=
  cob32 ^ 2 * atIndex coW32 n + cob32 * (cog32 + cob32 * coh32) * atIndex coV32 n

private def uAVq8 {K : Type} [Field K] (h w₀ w₁ w₂ w₃ w₄ : K) :=
  (((w₀ ^ 2 + h ^ 2 * w₁) ^ 2 + h ^ 6 * w₂) ^ 2 + h ^ 14 * w₃) ^ 2 + h ^ 30 * w₄

private theorem uBUb_128 : uAVq8 cog32 (at8 0) (at8 1) (at8 2) (at8 3) (at8 4) ≠ 0 := by decide +kernel

private theorem uD0t_128 (h x₀ x₁ x₂ x₃ : F) :
    uAVq8 h (h * x₀) (x₀ ^ 2 + h * x₁) (x₁ ^ 2 + h * x₂) (x₂ ^ 2 + h * x₃) (x₃ ^ 2) = 0 := by
  unfold uAVq8
  have h1 : (h * x₀) ^ 2 + h ^ 2 * (x₀ ^ 2 + h * x₁) = h ^ 3 * x₁ := by
    rw [mul_pow, mul_add, ← add_assoc, CharTwo.add_self_eq_zero]; ring
  have h2 : (h ^ 3 * x₁) ^ 2 + h ^ 6 * (x₁ ^ 2 + h * x₂) = h ^ 7 * x₂ := by
    rw [mul_pow, ← pow_mul, show 3 * 2 = 6 by decide, mul_add, ← add_assoc, CharTwo.add_self_eq_zero]; ring
  have h3 : (h ^ 7 * x₂) ^ 2 + h ^ 14 * (x₂ ^ 2 + h * x₃) = h ^ 15 * x₃ := by
    rw [mul_pow, ← pow_mul, show 7 * 2 = 14 by decide, mul_add, ← add_assoc, CharTwo.add_self_eq_zero]; ring
  rw [h1, h2, h3, mul_pow, ← pow_mul, show 15 * 2 = 30 by decide, CharTwo.add_self_eq_zero]

private theorem uCb3_128 (η : BF64 →+* F) (A : F[X]) (da : A.natDegree ≤ 8)
    {H : F[X]} (eq : C (η cob32) * H = C (η cog32)) :
    0 < (linear η coW32 - (H - C (η coh32)) * linear η coV32 + A ^ 2 - H * A).natDegree := by
  by_contra! lo
  let auxA := C (η cob32) * A
  have dz : auxA.natDegree ≤ 8 := (natDegree_C_mul_le _ _).trans da
  have k := natDegree_mul_le (p := (C (η cob32)) ^ 2)
    (q := linear η coW32 - (H - C (η coh32)) * linear η coV32 + A ^ 2 - H * A)
  rw [natDegree_pow, natDegree_C] at k
  have v : (C (η cob32)) ^ 2 * (linear η coW32 - (H - C (η coh32)) * linear η coV32 + A ^ 2 - H * A) =
      C (η (cob32 ^ 2)) * linear η coW32 + C (η (cob32 * (cog32 + cob32 * coh32))) * linear η coV32 +
      auxA ^ 2 + C (η cog32) * auxA := by
    simp only [auxA, sub_eq_add_neg, CharTwo.neg_eq, map_pow, map_mul, map_add]
    rw [← eq]; ring
  rw [v] at k
  have step (n : ℕ) : η (at8 n) = (auxA ^ 2).coeff (2 ^ n) + η cog32 * auxA.coeff (2 ^ n) := by
    have hi := coeff_eq_zero_of_natDegree_lt (n := 2 ^ n) (k.trans_lt (by have := (show 0 < (2 : ℕ) ^ n by positivity); omega))
    rw [coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, uek, uek] at hi
    rw [at8, map_add, map_mul, map_mul]
    rw [add_assoc] at hi
    exact (eq_neg_of_add_eq_zero_left hi).trans (CharTwo.neg_eq _)
  have no := (map_ne_zero η).mpr uBUb_128
  simp only [uAVq8, map_add, map_mul, map_pow, step, uAry] at no
  apply no
  norm_num [coeff_eq_zero_of_natDegree_lt (dz.trans_lt (show 8 < 16 by decide))]
  exact uD0t_128 _ _ _ _ _

private theorem uBkm_128 (η : BF64 →+* F) {e p : F[X]} (he : 0 < e.natDegree)
    (dp : p.natDegree ≤ e.natDegree + 8) {H : F[X]} (eq : C (η cob32) * H = C (η cog32)) :
    2 * e.natDegree < (e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e -
      (H - C (η coh32)) * (e * linear η coV32 + p) * e).natDegree := by
  obtain ⟨A, B, bl, ef⟩ := uASy e p he
  have en : e ≠ 0 := by intro z; rw [z, natDegree_zero] at he; omega
  have da := uBCZ A B e p _ en dp bl.le ef
  have o := uCb3_128 η A da eq
  have nz : linear η coW32 - (H - C (η coh32)) * linear η coV32 + A ^ 2 - H * A ≠ 0 := by
    intro z; rw [z, natDegree_zero] at o; omega
  have h := natDegree_mul (pow_ne_zero 2 en) nz
  rw [natDegree_pow] at h
  have b0 : η cob32 ≠ 0 := (map_ne_zero η).mpr (by decide +kernel)
  have d := congrArg natDegree eq
  rw [natDegree_C_mul b0, natDegree_C] at d
  have t : (B ^ 2 - H * B * e).natDegree ≤ 2 * e.natDegree := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_pow]
    exact max_le (by omega)
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have eq' : e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e -
      (H - C (η coh32)) * (e * linear η coV32 + p) * e =
      e ^ 2 * (linear η coW32 - (H - C (η coh32)) * linear η coV32 + A ^ 2 - H * A) +
      (B ^ 2 - H * B * e) := by
    rw [← ef, add_pow_char _ _ 2]; ring
  rw [eq', natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega

private theorem wlin32 : atIndex coW32 0 + coh32 * atIndex coV32 0 ≠ 0 := by decide +kernel

private theorem low8_128 (η : BF64 →+* F) {e p B J : F[X]}
    (he : 0 < e.natDegree) (cop : IsCoprime p e)
    (b : B.natDegree = 0) (j : J.natDegree = 0)
    (V W : F[X]) (v : V = e * linear η coV32 + p)
    (w : W = e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e - B * (V * e) - J * e ^ 2) :
    e.natDegree ≤ W.natDegree := by
  by_contra! low
  obtain ⟨U, R, rl, eq⟩ := uASy e p he
  have en : e ≠ 0 := by intro z; rw [z, natDegree_zero] at he; omega
  have rn : R ≠ 0 := by
    intro z
    have nd : e ∣ p := ⟨U, by rw [← eq, z, zero_add]⟩
    have uni := cop.isUnit_of_dvd' nd (dvd_refl e)
    have := natDegree_eq_zero_of_isUnit uni; omega
  let H := C (η coh32) + B
  let P := linear η coW32 + U ^ 2 - C (η coh32) * U - B * (linear η coV32 + U) - J
  have id : W = e ^ 2 * P + (R ^ 2 - H * R * e) := by
    rw [w, v, ← eq, add_pow_char _ _ 2]; unfold H P; ring
  have dh : H.natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv : (R ^ 2 - H * R * e).natDegree < 2 * e.natDegree := by
    have dn := (natDegree_mul_le (p := H * R) (q := e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]; omega
  have pz : P = 0 := by
    by_contra hp
    have d := natDegree_mul (pow_ne_zero 2 en) hp
    rw [natDegree_pow] at d
    rw [id, natDegree_add_eq_left_of_natDegree_lt (by omega)] at low; omega
  have hz : H = 0 := by
    by_contra hn
    have d := natDegree_mul (mul_ne_zero hn rn) en
    rw [natDegree_mul hn rn, dh] at d
    have := natDegree_pow R 2
    rw [id, pz, mul_zero, zero_add, natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low; omega
  have eb : B = C (η coh32) := by rw [eq_neg_of_add_eq_zero_right hz, CharTwo.neg_eq]
  have q : linear η coW32 + C (η coh32) * linear η coV32 + J + U ^ 2 = 0 := by
    have p0 : P = 0 := pz
    unfold P at p0; rw [eb] at p0
    have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    linear_combination p0 + C (η coh32) * U * h2 + (C (η coh32) * linear η coV32 + J) * h2
  -- Take coefficient at X^1: (U^2).coeff 1 = 0 and J.coeff 1 = 0, leaving W0[0] + h*V0[0] = 0!
  have c1 := congrArg (fun f : F[X] => f.coeff 1) q
  rw [coeff_zero, coeff_add, coeff_add, coeff_add, coeff_C_mul, uAry,
    coeff_eq_zero_of_natDegree_lt (by omega : J.natDegree < 1),
    show (1 : ℕ) = 2 ^ 0 by decide, uek, uek] at c1
  simp only [show ¬ (2 ∣ (2 : ℕ) ^ 0) by decide, ↓reduceIte, add_zero] at c1
  exact (map_ne_zero η).mpr wlin32 (by rw [map_add, map_mul]; exact c1)

private theorem drop32 (A B : F[X]) (hb : 0 < B.natDegree) :
    ∃ K : F[X], K.natDegree = 0 ∧ (A - K * B).natDegree ≤ A.natDegree ∧
      (A - K * B).natDegree ≠ B.natDegree ∧ ((A - K * B) = A ∨ (A - K * B).natDegree < B.natDegree) := by
  by_cases eq : A.natDegree = B.natDegree
  · let K := C (A.leadingCoeff / B.leadingCoeff)
    have b : B ≠ 0 := by intro e; rw [e, natDegree_zero] at hb; omega
    have r : (A - K * B).coeff B.natDegree = 0 := by
      unfold K
      rw [coeff_sub, coeff_C_mul, ← eq, coeff_natDegree, eq, coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b), sub_self]
    have l : (A - K * B).natDegree ≤ A.natDegree :=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans eq.ge))
    have n : (A - K * B).natDegree ≠ B.natDegree := by
      intro h; rw [← h, coeff_natDegree, leadingCoeff_eq_zero] at r; rw [r, natDegree_zero] at h; omega
    exact ⟨K, natDegree_C _, l, n, .inr (by omega)⟩
  · exact ⟨0, by simp, by simp, by simpa using eq, Or.inl (by simp)⟩

private theorem uAt5_32 (A B D : F[X]) (hb : 0 < B.natDegree) (hd : 0 < D.natDegree)
    (h : D.natDegree ≠ B.natDegree) :
    ∃ K J : F[X], K.natDegree = 0 ∧ J.natDegree = 0 ∧ (A - K * B - J * D).natDegree ≤ A.natDegree ∧
      (A - K * B - J * D).natDegree ≠ B.natDegree ∧ (A - K * B - J * D).natDegree ≠ D.natDegree := by
  by_cases lt : D.natDegree < B.natDegree
  · obtain ⟨K, k, kl, kn, _⟩ := drop32 A B hb
    obtain ⟨J, j, jl, jn, t⟩ := drop32 (A - K * B) D hd
    refine ⟨K, J, k, j, jl.trans kl, ?_, jn⟩
    rcases t with t | t; rw [t]; exact kn; omega
  · obtain ⟨J, j, jl, jn, _⟩ := drop32 A D hd
    obtain ⟨K, k, kl, kn, t⟩ := drop32 (A - J * D) B hb
    have sw : A - K * B - J * D = A - J * D - K * B := by ring
    refine ⟨K, J, k, j, ?_, ?_, ?_⟩
    · rw [sw]; exact kl.trans jl
    · rw [sw]; exact kn
    · rw [sw]; rcases t with t | t; rw [t]; exact jn; omega

theorem uDPm_128 [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0) (cop : IsCoprime p e)
    (lo : 16384 < max (128 * e.natDegree + 64) (128 * p.natDegree))
    (gap : p.natDegree = e.natDegree + 8) :
    (∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : F[X],
      let L := linear η low5; let r := e * linear η high5 + p
      a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
      a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
      a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 = 0 →
      a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 ∧ a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0) ∨
    (∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : F[X],
      let L := linear η low5; let r := e * linear η high5 + p
      a₀ ^ 128 * e ^ 3 + a₁ ^ 128 * r * e ^ 2 + a₂ ^ 128 * r ^ 2 * e + a₃ ^ 128 * r ^ 3 +
        b₀ ^ 128 * L * e ^ 3 + b₁ ^ 128 * L * r * e ^ 2 + b₂ ^ 128 * L * r ^ 2 * e + b₃ ^ 128 * L * r ^ 3 = 0 →
      a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, eT, eV, eW, eN, ea, eb, ej, ek, em, en0, ec, ed, eg, eh, eu, et⟩ := uASq_128 η
  let L := linear η low5; let R := e * linear η high5 + p
  have dl : L.natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  have he : 0 < e.natDegree := by omega
  have dj : j.natDegree = 0 := by rw [ej]; exact natDegree_C _
  let V := e * V₀ + p
  have dv : V.natDegree = e.natDegree + 16 := by
    have z := natDegree_mul en (ndne32 dv0 (by decide))
    unfold V; rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
  have vn := ndne32 dv (by omega)
  let W₁ := e ^ 2 * W₀ + p ^ 2 - h * p * e
  have dw1 : W₁.natDegree ≤ 2 * e.natDegree + 16 := by
    have a1 : (e ^ 2 * W₀).natDegree ≤ 2 * e.natDegree + 16 := natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
    have a2 : (p ^ 2).natDegree ≤ 2 * e.natDegree + 16 := by rw [natDegree_pow]; omega
    have a3 : (h * p * e).natDegree ≤ 2 * e.natDegree + 16 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold W₁; exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le a1 a2)) a3)
  have dve : (V * e).natDegree = 2 * e.natDegree + 16 := by rw [natDegree_mul vn en, dv]; omega
  have de2 : (e ^ 2).natDegree = 2 * e.natDegree := natDegree_pow e 2
  obtain ⟨B, J, dB, dJ, wle, wnv, wne⟩ := uAt5_32 W₁ (V * e) (e ^ 2) (by omega) (by omega) (by omega)
  let W := W₁ - B * (V * e) - J * e ^ 2
  have wle' : W.natDegree ≤ W₁.natDegree := wle
  have wnv' : W.natDegree ≠ (V * e).natDegree := wnv
  have wne' : W.natDegree ≠ (e ^ 2).natDegree := wne
  have pv : V = e * linear η coV32 + p := by unfold V; rw [eV]
  have pw : W = e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e - B * (V * e) - J * e ^ 2 := by
    unfold W W₁; rw [eW, eh]
  have low := low8_128 η he cop dB dJ V W pv pw
  have wn : W ≠ 0 := by intro wz; rw [wz, natDegree_zero] at low; omega
  have rv : R = V + (a * L + b * T + c) * e := by unfold V L R; rw [rr]; ring
  have rw0 : R ^ 2 = W + (h + B) * (V * e) + (d * L + g * T + (u + J)) * e ^ 2 := by
    unfold W W₁ V L R; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  have ph' : udn128 (h + B) := ph.add (u6g_128 dB)
  have pu' : udn128 (u + J) := pu.add (u6g_128 dJ)
  have dh' : (h + B).natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases big : 2 * e.natDegree < W.natDegree + 16
  · left
    exact uBAw_128 en dl dt (V := V) (W := W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      an bn da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  · right
    have D : b * (h + B) - g ≠ 0 := by
      intro z
      have eq := sub_eq_zero.mp z
      rw [eb, eg] at eq
      have big' := uBkm_128 η he gap.le eq
      have eq' : e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e -
          ((h + B) - C (η coh32)) * (e * linear η coV32 + p) * e = W + J * e ^ 2 := by
        rw [← eh, pw, pv, ← eh]; ring
      rw [eq'] at big'
      have t0 : (W + J * e ^ 2).natDegree ≤ 2 * e.natDegree :=
        (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      omega
    exact uAz6_128 en dl dt dv (W := W) (by omega) (by decide) (by decide)
      bn D da db dd dg dh' dj pa pb pj pk pc pd pg ph' pu' ll rv rw0


-- === 64.76 Director Overlay: H=32 3x4 grid (uBAw34_128, uAz7_76_34_128, uAuI76_34_128, uDPm76_34_128) ===
private theorem uCOC_128_gen {ι : Type} [Fintype ι] (w P : ι → F[X])
    (nn : ∀ j, P j ≠ 0)
    (sep : Function.Injective (fun j => (P j).natDegree % 128))
    (eq : (∑ j, (w j) ^ 128 * P j) = 0) : ∀ j, w j = 0 := by
  classical
  intro k; by_contra n
  have ne : (Finset.univ.filter (fun i => w i ≠ 0)).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, n⟩⟩
  let deg := fun i => ((w i) ^ 128 * P i).natDegree
  have md (i : ι) (h : w i ≠ 0) : deg i % 128 = (P i).natDegree % 128 := by
    unfold deg; rw [natDegree_mul (pow_ne_zero _ h) (nn i), natDegree_pow]; omega
  obtain ⟨i, hi, top⟩ := Finset.exists_max_image _ deg ne
  have wi := (Finset.mem_filter.mp hi).2
  have e := congrArg (fun f : F[X] => f.coeff (deg i)) eq
  rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single i] at e
  · exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 128 wi) (nn i))) e
  · intro j _ hji
    by_cases wj : w j = 0
    · simp [wj]
    apply coeff_eq_zero_of_natDegree_lt
    have le := top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, wj⟩)
    apply lt_of_le_of_ne le
    intro same
    exact hji (sep (by dsimp only; rw [← md j wj, ← md i wi, same]))
  · simp

private theorem uAz8_12_128 {x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : F[X]}
    (p0 : udn128 x0) (p1 : udn128 x1) (p2 : udn128 x2) (p3 : udn128 x3)
    (p4 : udn128 y0) (p5 : udn128 y1) (p6 : udn128 y2) (p7 : udn128 y3)
    (p8 : udn128 z0) (p9 : udn128 z1) (p10 : udn128 z2) (p11 : udn128 z3)
    (P : Fin 12 → F[X])
    (nn : ∀ j, P j ≠ 0)
    (sep : Function.Injective (fun j : Fin 12 => (P j).natDegree % 128))
    (eq : x0 * P 0 + x1 * P 1 + x2 * P 2 + x3 * P 3 +
          y0 * P 4 + y1 * P 5 + y2 * P 6 + y3 * P 7 +
          z0 * P 8 + z1 * P 9 + z2 * P 10 + z3 * P 11 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧
    z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0 := by
  obtain ⟨a0, rfl⟩ := p0; obtain ⟨a1, rfl⟩ := p1; obtain ⟨a2, rfl⟩ := p2; obtain ⟨a3, rfl⟩ := p3
  obtain ⟨b0, rfl⟩ := p4; obtain ⟨b1, rfl⟩ := p5; obtain ⟨b2, rfl⟩ := p6; obtain ⟨b3, rfl⟩ := p7
  obtain ⟨c0, rfl⟩ := p8; obtain ⟨c1, rfl⟩ := p9; obtain ⟨c2, rfl⟩ := p10; obtain ⟨c3, rfl⟩ := p11
  let w : Fin 12 → F[X] := ![a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3]
  have hsum : (∑ j : Fin 12, (w j) ^ 128 * P j) = 0 := by
    rw [show (∑ j : Fin 12, (w j) ^ 128 * P j) =
      a0 ^ 128 * P 0 + a1 ^ 128 * P 1 + a2 ^ 128 * P 2 + a3 ^ 128 * P 3 +
      b0 ^ 128 * P 4 + b1 ^ 128 * P 5 + b2 ^ 128 * P 6 + b3 ^ 128 * P 7 +
      c0 ^ 128 * P 8 + c1 ^ 128 * P 9 + c2 ^ 128 * P 10 + c3 ^ 128 * P 11 by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, w,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      change a0 ^ 128 * P 0 + (a1 ^ 128 * P 1 + (a2 ^ 128 * P 2 + (a3 ^ 128 * P 3 +
        (b0 ^ 128 * P 4 + (b1 ^ 128 * P 5 + (b2 ^ 128 * P 6 + (b3 ^ 128 * P 7 +
        (c0 ^ 128 * P 8 + (c1 ^ 128 * P 9 + (c2 ^ 128 * P 10 + c3 ^ 128 * P 11)))))))))) = _
      ring]
    exact eq
  have hz := uCOC_128_gen w P nn sep hsum
  have h0 : a0 = 0 := hz 0; have h1 : a1 = 0 := hz 1; have h2 : a2 = 0 := hz 2; have h3 : a3 = 0 := hz 3
  have h4 : b0 = 0 := hz 4; have h5 : b1 = 0 := hz 5; have h6 : b2 = 0 := hz 6; have h7 : b3 = 0 := hz 7
  have h8 : c0 = 0 := hz 8; have h9 : c1 = 0 := hz 9; have h10 : c2 = 0 := hz 10; have h11 : c3 = 0 := hz 11
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem uBky34_128 (q v w : ℕ)
    (vp : q < v + 16) (vl : v < q + 32) (wp : q < w + 16) (wl : w < q + 64)
    (nw : w ≠ q + 32) (ne : w ≠ v) (lt : w < v + 32) (nl : v < w + 32)
    (nv : v ≠ q) (nu : w ≠ q) :
    Function.Injective (fun j : Fin 12 =>
      ![q, q + 64, q + 32, q + 96, v, 64 + v, 32 + v, 96 + v,
        w, 64 + w, 32 + w, 96 + w] j % 128) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

private theorem grid32_34 {E L T V W N a b D G : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dv : V.natDegree + E.natDegree = v) (dw : W.natDegree = w)
    (dn : N.natDegree ≤ 16) (vn : V ≠ 0) (wn : W ≠ 0)
    (vp : 2 * E.natDegree < v + 16) (vl : v < 2 * E.natDegree + 32)
    (wp : 2 * E.natDegree < w + 16) (wl : w < 2 * E.natDegree + 64)
    (nw : w ≠ 2 * E.natDegree + 32) (ne : w ≠ v) (lt : w < v + 32) (nl : v < w + 32)
    (nv : v ≠ 2 * E.natDegree) (nu : w ≠ 2 * E.natDegree)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dD : D.natDegree = 0) (dG : G.natDegree = 0)
    {x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : F[X]}
    (p0 : udn128 x0) (p1 : udn128 x1) (p2 : udn128 x2) (p3 : udn128 x3)
    (p4 : udn128 y0) (p5 : udn128 y1) (p6 : udn128 y2) (p7 : udn128 y3)
    (p8 : udn128 z0) (p9 : udn128 z1) (p10 : udn128 z2) (p11 : udn128 z3)
    (eq : x0 * E ^ 2 + x1 * (L * E ^ 2) + x2 * (T * E ^ 2) + x3 * (L * T * E ^ 2) +
          y0 * (V * E) + y1 * (L * (V * E)) +
          y2 * (T * (V * E) + b * N * E ^ 2) +
          y3 * (L * T * (V * E) + a * N * E ^ 2 + b * L * N * E ^ 2) +
          z0 * W + z1 * (L * W) +
          z2 * (T * W + G * N * E ^ 2) +
          z3 * (L * T * W + D * N * E ^ 2 + G * L * N * E ^ 2) = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧
    z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0 := by
  have ln := ndne32 dl (by decide)
  have tn := ndne32 dt (by decide)
  have e2 := pow_ne_zero 2 en
  have d0 : (E ^ 2).natDegree = 2 * E.natDegree := natDegree_pow E 2
  have d1 : (L * E ^ 2).natDegree = 2 * E.natDegree + 64 := by rw [natDegree_mul ln e2, d0, dl]; omega
  have d2 : (T * E ^ 2).natDegree = 2 * E.natDegree + 32 := by rw [natDegree_mul tn e2, d0, dt]; omega
  have d3 : (L * T * E ^ 2).natDegree = 2 * E.natDegree + 96 := by
    rw [natDegree_mul (mul_ne_zero ln tn) e2, natDegree_mul ln tn, d0, dl, dt]; omega
  have d4 : (V * E).natDegree = v := by rw [natDegree_mul vn en]; omega
  have d5 : (L * (V * E)).natDegree = 64 + v := by rw [natDegree_mul ln (mul_ne_zero vn en), dl, d4]
  have nlow (c : F[X]) (hc : c.natDegree = 0) : (c * N * E ^ 2).natDegree ≤ 2 * E.natDegree + 16 :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have lnlow (c : F[X]) (hc : c.natDegree = 0) : (c * L * N * E ^ 2).natDegree ≤ 2 * E.natDegree + 80 := by
    have h1 : (c * L).natDegree ≤ 64 := natDegree_mul_le.trans (by omega)
    have h2 : (c * L * N).natDegree ≤ 80 := natDegree_mul_le.trans (by omega)
    exact natDegree_mul_le.trans (by rw [d0]; omega)
  have d6 : (T * (V * E) + b * N * E ^ 2).natDegree = 32 + v := by
    have h : (T * (V * E)).natDegree = 32 + v := by rw [natDegree_mul tn (mul_ne_zero vn en), dt, d4]
    have := nlow b db
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d7 : (L * T * (V * E) + a * N * E ^ 2 + b * L * N * E ^ 2).natDegree = 96 + v := by
    have h : (L * T * (V * E)).natDegree = 96 + v := by
      rw [natDegree_mul (mul_ne_zero ln tn) (mul_ne_zero vn en), natDegree_mul ln tn, dl, dt, d4]
    have h1 := nlow a da
    have h2 := lnlow b db
    have h3 : (L * T * (V * E) + a * N * E ^ 2).natDegree = 96 + v :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h3
  have d9 : (L * W).natDegree = 64 + w := by rw [natDegree_mul ln wn, dl, dw]
  have d10 : (T * W + G * N * E ^ 2).natDegree = 32 + w := by
    have h : (T * W).natDegree = 32 + w := by rw [natDegree_mul tn wn, dt, dw]
    have := nlow G dG
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d11 : (L * T * W + D * N * E ^ 2 + G * L * N * E ^ 2).natDegree = 96 + w := by
    have h : (L * T * W).natDegree = 96 + w := by
      rw [natDegree_mul (mul_ne_zero ln tn) wn, natDegree_mul ln tn, dl, dt, dw]
    have h1 := nlow D dD
    have h2 := lnlow G dG
    have h3 : (L * T * W + D * N * E ^ 2).natDegree = 96 + w :=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h3
  let P : Fin 12 → F[X] := ![E ^ 2, L * E ^ 2, T * E ^ 2, L * T * E ^ 2,
    V * E, L * (V * E), T * (V * E) + b * N * E ^ 2,
    L * T * (V * E) + a * N * E ^ 2 + b * L * N * E ^ 2,
    W, L * W, T * W + G * N * E ^ 2, L * T * W + D * N * E ^ 2 + G * L * N * E ^ 2]
  have nn : ∀ j : Fin 12, P j ≠ 0 := by
    intro j; fin_cases j
    · exact e2
    · exact mul_ne_zero ln e2
    · exact mul_ne_zero tn e2
    · exact mul_ne_zero (mul_ne_zero ln tn) e2
    · exact mul_ne_zero vn en
    · exact mul_ne_zero ln (mul_ne_zero vn en)
    · exact ndne32 d6 (by omega)
    · exact ndne32 d7 (by omega)
    · exact wn
    · exact mul_ne_zero ln wn
    · exact ndne32 d10 (by omega)
    · exact ndne32 d11 (by omega)
  have degs : (fun j : Fin 12 => (P j).natDegree % 128) =
      (fun j : Fin 12 => ![2 * E.natDegree, 2 * E.natDegree + 64, 2 * E.natDegree + 32,
        2 * E.natDegree + 96, v, 64 + v, 32 + v, 96 + v,
        w, 64 + w, 32 + w, 96 + w] j % 128) := by
    funext j; fin_cases j <;> simp [P, d0, d1, d2, d3, d4, d5, d6, d7, dw, d9, d10, d11]
  refine uAz8_12_128 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 P nn ?_ eq
  rw [degs]
  exact uBky34_128 (2 * E.natDegree) v w vp vl wp wl nw ne lt nl nv nu

private theorem tri32_34 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dv : V.natDegree + E.natDegree = v) (dw : W.natDegree = w)
    (dn : N.natDegree ≤ 16) (vn : V ≠ 0) (wn : W ≠ 0)
    (vp : 2 * E.natDegree < v + 16) (vl : v < 2 * E.natDegree + 32)
    (wp : 2 * E.natDegree < w + 16) (wl : w < 2 * E.natDegree + 64)
    (nw : w ≠ 2 * E.natDegree + 32) (ne : w ≠ v) (lt : w < v + 32) (nl : v < w + 32)
    (nv : v ≠ 2 * E.natDegree) (nu : w ≠ 2 * E.natDegree)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dd : d.natDegree = 0) (dg : g.natDegree = 0)
    (dh : h.natDegree = 0)
    (pa : udn128 a) (pb : udn128 b) (pj : udn128 j) (pk : udn128 k) (pm : udn128 m)
    (pn : udn128 n) (pc : udn128 c) (pd : udn128 d) (pg : udn128 g) (ph : udn128 h)
    (pu : udn128 u) (pt : udn128 t)
    (ll : L ^ 2 = T + j * L + k) (tt : T ^ 2 = N + m * T + n * L + t)
    (rv : R = V + (a * L + b * T + c) * E)
    (rw0 : R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)
    {x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : F[X]}
    (p0 : udn128 x0) (p1 : udn128 x1) (p2 : udn128 x2) (p3 : udn128 x3)
    (p4 : udn128 y0) (p5 : udn128 y1) (p6 : udn128 y2) (p7 : udn128 y3)
    (p8 : udn128 z0) (p9 : udn128 z1) (p10 : udn128 z2) (p11 : udn128 z3)
    (eq : (x0 + x1 * L + x2 * T + x3 * L * T) * E ^ 2 +
          (y0 + y1 * L + y2 * T + y3 * L * T) * R * E +
          (z0 + z1 * L + z2 * T + z3 * L * T) * R ^ 2 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧
    z0 = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0 := by
  have dD : (d - a * h).natDegree = 0 := Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG : (g - b * h).natDegree = 0 := Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  let B0 := a * y0 + d * z0; let C0 := b * y0 + g * z0
  let B1 := a * y1 + d * z1; let C1 := b * y1 + g * z1
  let B2 := a * y2 + d * z2; let C2 := b * y2 + g * z2
  let B3 := a * y3 + d * z3; let C3 := b * y3 + g * z3
  have pB0 : udn128 B0 := (pa.mul p4).add (pd.mul p8)
  have pC0 : udn128 C0 := (pb.mul p4).add (pg.mul p8)
  have pB1 : udn128 B1 := (pa.mul p5).add (pd.mul p9)
  have pC1 : udn128 C1 := (pb.mul p5).add (pg.mul p9)
  have pB2 : udn128 B2 := (pa.mul p6).add (pd.mul p10)
  have pC2 : udn128 C2 := (pb.mul p6).add (pg.mul p10)
  have pB3 : udn128 B3 := (pa.mul p7).add (pd.mul p11)
  have pC3 : udn128 C3 := (pb.mul p7).add (pg.mul p11)
  have A0 : udn128 (x0 + c * y0 + u * z0 + B1 * k + C2 * t + B3 * t + C3 * (n * k)) :=
    (((((p0.add (pc.mul p4)).add (pu.mul p8)).add (pB1.mul pk)).add (pC2.mul pt)).add (pB3.mul pt)).add (pC3.mul (pn.mul pk))
  have A1 : udn128 (x1 + c * y1 + u * z1 + B0 + B1 * j + C2 * n + B3 * n + C3 * (n * j + t)) :=
    ((((((p1.add (pc.mul p5)).add (pu.mul p9)).add pB0).add (pB1.mul pj)).add (pC2.mul pn)).add (pB3.mul pn)).add (pC3.mul ((pn.mul pj).add pt))
  have A2 : udn128 (x2 + c * y2 + u * z2 + C0 + B1 + C2 * m + B3 * (m + k) + C3 * n) :=
    ((((((p2.add (pc.mul p6)).add (pu.mul p10)).add pC0).add pB1).add (pC2.mul pm)).add (pB3.mul (pm.add pk))).add (pC3.mul pn)
  have A3 : udn128 (x3 + c * y3 + u * z3 + C1 + B2 + B3 * j + C3 * m) :=
    (((((p3.add (pc.mul p7)).add (pu.mul p11)).add pC1).add pB2).add (pB3.mul pj)).add (pC3.mul pm)
  have q := grid32_34 en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu da db dD dG
    A0 A1 A2 A3 (p4.add (ph.mul p8)) (p5.add (ph.mul p9)) (p6.add (ph.mul p10)) (p7.add (ph.mul p11))
    p8 p9 p10 p11 (by
      rw [rw0, rv] at eq
      unfold B0 C0 B1 C1 B2 C2 B3 C3
      linear_combination eq - (B1 + C3 * n + B3 * T) * E ^ 2 * ll - (C2 + B3 + C3 * L) * E ^ 2 * tt)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, rfl, rfl, rfl, rfl⟩ := q
  simp only [mul_zero, add_zero] at r4 r5 r6 r7
  simp only [B0, C0, B1, C1, B2, C2, B3, C3, r4, r5, r6, r7, mul_zero, zero_mul, add_zero] at r0 r1 r2 r3
  exact ⟨r0, r1, r2, r3, r4, r5, r6, r7, rfl, rfl, rfl, rfl⟩

theorem uBAw34_128 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w : ℕ}
    (en : E ≠ 0) (dl : L.natDegree = 64) (dt : T.natDegree = 32)
    (dv : V.natDegree + E.natDegree = v) (dw : W.natDegree = w)
    (dn : N.natDegree ≤ 16) (vn : V ≠ 0) (wn : W ≠ 0)
    (vp : 2 * E.natDegree < v + 16) (vl : v < 2 * E.natDegree + 32)
    (wp : 2 * E.natDegree < w + 16) (wl : w < 2 * E.natDegree + 64)
    (nw : w ≠ 2 * E.natDegree + 32) (ne : w ≠ v) (lt : w < v + 32) (nl : v < w + 32)
    (nv : v ≠ 2 * E.natDegree) (nu : w ≠ 2 * E.natDegree)
    (da : a.natDegree = 0) (db : b.natDegree = 0) (dd : d.natDegree = 0) (dg : g.natDegree = 0)
    (dh : h.natDegree = 0)
    (pa : udn128 a) (pb : udn128 b) (pj : udn128 j) (pk : udn128 k) (pm : udn128 m)
    (pn : udn128 n) (pc : udn128 c) (pd : udn128 d) (pg : udn128 g) (ph : udn128 h)
    (pu : udn128 u) (pt : udn128 t)
    (ll : L ^ 2 = T + j * L + k) (tt : T ^ 2 = N + m * T + n * L + t)
    (rv : R = V + (a * L + b * T + c) * E)
    (rw0 : R ^ 2 = W + h * (V * E) + (d * L + g * T + u) * E ^ 2)
    (x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 : F[X])
    (rel : x0 ^ 128 * E ^ 2 + y0 ^ 128 * R * E + z0 ^ 128 * R ^ 2 +
           x1 ^ 128 * L * E ^ 2 + y1 ^ 128 * L * R * E + z1 ^ 128 * L * R ^ 2 +
           x2 ^ 128 * L ^ 2 * E ^ 2 + y2 ^ 128 * L ^ 2 * R * E + z2 ^ 128 * L ^ 2 * R ^ 2 +
           x3 ^ 128 * L ^ 3 * E ^ 2 + y3 ^ 128 * L ^ 3 * R * E + z3 ^ 128 * L ^ 3 * R ^ 2 = 0) :
    x0 = 0 ∧ y0 = 0 ∧ z0 = 0 ∧ x1 = 0 ∧ y1 = 0 ∧ z1 = 0 ∧
    x2 = 0 ∧ y2 = 0 ∧ z2 = 0 ∧ x3 = 0 ∧ y3 = 0 ∧ z3 = 0 := by
  have pw := udn128.pow (F := F)
  have l3 : L ^ 3 = L * T + j * T + (j * j + k) * L + j * k := by
    linear_combination (L + j) * ll
  have pjjk : udn128 (j * j + k) := (pj.mul pj).add pk
  have pjk : udn128 (j * k) := pj.mul pk
  have q := tri32_34 en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    (((pw x0).add (pk.mul (pw x2))).add (pjk.mul (pw x3)))
    (((pw x1).add (pj.mul (pw x2))).add (pjjk.mul (pw x3)))
    ((pw x2).add (pj.mul (pw x3))) (pw x3)
    (((pw y0).add (pk.mul (pw y2))).add (pjk.mul (pw y3)))
    (((pw y1).add (pj.mul (pw y2))).add (pjjk.mul (pw y3)))
    ((pw y2).add (pj.mul (pw y3))) (pw y3)
    (((pw z0).add (pk.mul (pw z2))).add (pjk.mul (pw z3)))
    (((pw z1).add (pj.mul (pw z2))).add (pjjk.mul (pw z3)))
    ((pw z2).add (pj.mul (pw z3))) (pw z3) (by
      rw [l3, ll] at rel
      linear_combination rel)
  obtain ⟨hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3, hz0, hz1, hz2, hz3⟩ := q
  simp only [hx3, hy3, hz3, mul_zero, add_zero] at hx2 hy2 hz2 hx1 hy1 hz1 hx0 hy0 hz0
  simp only [hx2, hy2, hz2, mul_zero, add_zero] at hx1 hy1 hz1 hx0 hy0 hz0
  exact ⟨eq_zero_of_pow_eq_zero hx0, eq_zero_of_pow_eq_zero hy0, eq_zero_of_pow_eq_zero hz0,
    eq_zero_of_pow_eq_zero hx1, eq_zero_of_pow_eq_zero hy1, eq_zero_of_pow_eq_zero hz1,
    eq_zero_of_pow_eq_zero hx2, eq_zero_of_pow_eq_zero hy2, eq_zero_of_pow_eq_zero hz2,
    eq_zero_of_pow_eq_zero hx3, eq_zero_of_pow_eq_zero hy3, eq_zero_of_pow_eq_zero hz3⟩

theorem uAz7_76_34_128 [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0)
    (hi : p.natDegree < e.natDegree + 32)
    (bad4 : p.natDegree ≠ e.natDegree + 4) (bad8 : p.natDegree ≠ e.natDegree + 8)
    (bad16 : p.natDegree ≠ e.natDegree + 16)
    (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 : F[X])
    (rel : let L := linear η low5; let r := e * linear η high5 + p
      a0 ^ 128 * e ^ 2 + b0 ^ 128 * r * e + c0 ^ 128 * r ^ 2 +
      a1 ^ 128 * L * e ^ 2 + b1 ^ 128 * L * r * e + c1 ^ 128 * L * r ^ 2 +
      a2 ^ 128 * L ^ 2 * e ^ 2 + b2 ^ 128 * L ^ 2 * r * e + c2 ^ 128 * L ^ 2 * r ^ 2 +
      a3 ^ 128 * L ^ 3 * e ^ 2 + b3 ^ 128 * L ^ 3 * r * e + c3 ^ 128 * L ^ 3 * r ^ 2 = 0) :
    a0 = 0 ∧ b0 = 0 ∧ c0 = 0 ∧ a1 = 0 ∧ b1 = 0 ∧ c1 = 0 ∧
    a2 = 0 ∧ b2 = 0 ∧ c2 = 0 ∧ a3 = 0 ∧ b3 = 0 ∧ c3 = 0 := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, _⟩ := uASq_128 η
  let L := linear η low5; let R := e * linear η high5 + p
  have dl : L.natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  let V := e * V₀ + p; let W := e ^ 2 * W₀ + p ^ 2 - h * p * e
  let v := max 16 (p.natDegree - e.natDegree)
  let w := max 8 (2 * p.natDegree - 2 * e.natDegree)
  have dv : V.natDegree = e.natDegree + v := by
    have j := natDegree_mul en (ndne32 dv0 (by decide))
    unfold V v
    by_cases a : p.natDegree < e.natDegree + 16
    · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
    · rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]; omega
  have dw : W.natDegree = 2 * e.natDegree + w := by
    have j := natDegree_mul (pow_ne_zero 2 en) (ndne32 dw0 (by decide))
    rw [natDegree_pow] at j
    have d0 := natDegree_pow p 2
    have low := (natDegree_mul_le (p := h * p) (q := e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x : (e ^ 2 * W₀ + p ^ 2).natDegree = 2 * e.natDegree + w := by
      unfold w
      by_cases a : p.natDegree < e.natDegree + 4
      · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
      · rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]; omega
    unfold W; unfold w at *
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]; omega
  have vn := ndne32 dv (by unfold v; omega)
  have wn := ndne32 dw (by unfold w; omega)
  have rv : R = V + (a * L + b * T + c) * e := by unfold R V L; rw [rr]; ring
  have rw0 : R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2 := by
    unfold R W V L; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  exact uBAw34_128 en dl dt (V := V) (W := W) (v := 2 * e.natDegree + v) (w := 2 * e.natDegree + w)
    (by omega) dw dn vn wn
    (by unfold v; omega) (by unfold v; omega) (by unfold w; omega) (by unfold w; omega)
    (by unfold w; omega) (by unfold v w; omega) (by unfold v w; omega) (by unfold v w; omega)
    (by unfold v; omega) (by unfold w; omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 rel

theorem uAuI76_34_128 [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0)
    (he : 0 < e.natDegree) (gap : p.natDegree = e.natDegree + 4)
    (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 : F[X])
    (rel : let L := linear η low5; let r := e * linear η high5 + p
      a0 ^ 128 * e ^ 2 + b0 ^ 128 * r * e + c0 ^ 128 * r ^ 2 +
      a1 ^ 128 * L * e ^ 2 + b1 ^ 128 * L * r * e + c1 ^ 128 * L * r ^ 2 +
      a2 ^ 128 * L ^ 2 * e ^ 2 + b2 ^ 128 * L ^ 2 * r * e + c2 ^ 128 * L ^ 2 * r ^ 2 +
      a3 ^ 128 * L ^ 3 * e ^ 2 + b3 ^ 128 * L ^ 3 * r * e + c3 ^ 128 * L ^ 3 * r ^ 2 = 0) :
    a0 = 0 ∧ b0 = 0 ∧ c0 = 0 ∧ a1 = 0 ∧ b1 = 0 ∧ c1 = 0 ∧
    a2 = 0 ∧ b2 = 0 ∧ c2 = 0 ∧ a3 = 0 ∧ b3 = 0 ∧ c3 = 0 := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, _, _, w₀, _, _, _, _, _, _, _, _, _, _, h₀, _⟩ := uASq_128 η
  let L := linear η low5; let R := e * linear η high5 + p
  have dl : L.natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  let V := e * V₀ + p; let W := e ^ 2 * W₀ + p ^ 2 - h * p * e
  have nz : V₀ ≠ 0 := by intro z; rw [z, natDegree_zero] at dv0; omega
  have dv : V.natDegree = e.natDegree + 16 := by
    have k := natDegree_mul en nz; unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
  have wlo : 2 * e.natDegree < W.natDegree := by
    unfold W; rw [w₀, h₀]; exact uBko_128 η he gap.le
  have whi : W.natDegree ≤ 2 * e.natDegree + 8 := by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_pow]; omega)) (by rw [natDegree_pow]; omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have vn := ndne32 dv (by omega)
  have wn := ndne32 (rfl : W.natDegree = W.natDegree) (by omega)
  have rv : R = V + (a * L + b * T + c) * e := by unfold R V L; rw [rr]; ring
  have rw0 : R ^ 2 = W + h * (V * e) + (d * L + g * T + u) * e ^ 2 := by
    unfold R W V L; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  exact uBAw34_128 en dl dt (V := V) (W := W) (v := 2 * e.natDegree + 16) (w := W.natDegree)
    (by omega) rfl dn vn wn
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 rel

theorem uDPm76_34_128 [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0) (cop : IsCoprime p e)
    (he : 0 < e.natDegree) (gap : p.natDegree = e.natDegree + 8) :
    (∀ a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 : F[X],
      let L := linear η low5; let r := e * linear η high5 + p
      a0 ^ 128 * e ^ 2 + b0 ^ 128 * r * e + c0 ^ 128 * r ^ 2 +
      a1 ^ 128 * L * e ^ 2 + b1 ^ 128 * L * r * e + c1 ^ 128 * L * r ^ 2 +
      a2 ^ 128 * L ^ 2 * e ^ 2 + b2 ^ 128 * L ^ 2 * r * e + c2 ^ 128 * L ^ 2 * r ^ 2 +
      a3 ^ 128 * L ^ 3 * e ^ 2 + b3 ^ 128 * L ^ 3 * r * e + c3 ^ 128 * L ^ 3 * r ^ 2 = 0 →
      a0 = 0 ∧ b0 = 0 ∧ c0 = 0 ∧ a1 = 0 ∧ b1 = 0 ∧ c1 = 0 ∧
      a2 = 0 ∧ b2 = 0 ∧ c2 = 0 ∧ a3 = 0 ∧ b3 = 0 ∧ c3 = 0) ∨
    (∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : F[X],
      let L := linear η low5; let r := e * linear η high5 + p
      a₀ ^ 128 * e ^ 3 + a₁ ^ 128 * r * e ^ 2 + a₂ ^ 128 * r ^ 2 * e + a₃ ^ 128 * r ^ 3 +
        b₀ ^ 128 * L * e ^ 3 + b₁ ^ 128 * L * r * e ^ 2 + b₂ ^ 128 * L * r ^ 2 * e + b₃ ^ 128 * L * r ^ 3 = 0 →
      a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, eT, eV, eW, eN, ea, eb, ej, ek, em, en0, ec, ed, eg, eh, eu, et⟩ := uASq_128 η
  let L := linear η low5; let R := e * linear η high5 + p
  have dl : L.natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  have dj : j.natDegree = 0 := by rw [ej]; exact natDegree_C _
  let V := e * V₀ + p
  have dv : V.natDegree = e.natDegree + 16 := by
    have z := natDegree_mul en (ndne32 dv0 (by decide))
    unfold V; rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
  have vn := ndne32 dv (by omega)
  let W₁ := e ^ 2 * W₀ + p ^ 2 - h * p * e
  have dw1 : W₁.natDegree ≤ 2 * e.natDegree + 16 := by
    have a1 : (e ^ 2 * W₀).natDegree ≤ 2 * e.natDegree + 16 := natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
    have a2 : (p ^ 2).natDegree ≤ 2 * e.natDegree + 16 := by rw [natDegree_pow]; omega
    have a3 : (h * p * e).natDegree ≤ 2 * e.natDegree + 16 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    unfold W₁; exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le a1 a2)) a3)
  have dve : (V * e).natDegree = 2 * e.natDegree + 16 := by rw [natDegree_mul vn en, dv]; omega
  have de2 : (e ^ 2).natDegree = 2 * e.natDegree := natDegree_pow e 2
  obtain ⟨B, J, dB, dJ, wle, wnv, wne⟩ := uAt5_32 W₁ (V * e) (e ^ 2) (by omega) (by omega) (by omega)
  let W := W₁ - B * (V * e) - J * e ^ 2
  have wle' : W.natDegree ≤ W₁.natDegree := wle
  have wnv' : W.natDegree ≠ (V * e).natDegree := wnv
  have wne' : W.natDegree ≠ (e ^ 2).natDegree := wne
  have pv : V = e * linear η coV32 + p := by unfold V; rw [eV]
  have pw : W = e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e - B * (V * e) - J * e ^ 2 := by
    unfold W W₁; rw [eW, eh]
  have low := low8_128 η he cop dB dJ V W pv pw
  have wn : W ≠ 0 := by intro wz; rw [wz, natDegree_zero] at low; omega
  have rv : R = V + (a * L + b * T + c) * e := by unfold V L R; rw [rr]; ring
  have rw0 : R ^ 2 = W + (h + B) * (V * e) + (d * L + g * T + (u + J)) * e ^ 2 := by
    unfold W W₁ V L R; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  have ph' : udn128 (h + B) := ph.add (u6g_128 dB)
  have pu' : udn128 (u + J) := pu.add (u6g_128 dJ)
  have dh' : (h + B).natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases big : 2 * e.natDegree < W.natDegree + 16
  · left
    exact uBAw34_128 en dl dt (V := V) (W := W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  · right
    have D : b * (h + B) - g ≠ 0 := by
      intro z
      have eq := sub_eq_zero.mp z
      rw [eb, eg] at eq
      have big' := uBkm_128 η he gap.le eq
      have eq' : e ^ 2 * linear η coW32 + p ^ 2 - C (η coh32) * p * e -
          ((h + B) - C (η coh32)) * (e * linear η coV32 + p) * e = W + J * e ^ 2 := by
        rw [← eh, pw, pv, ← eh]; ring
      rw [eq'] at big'
      have t0 : (W + J * e ^ 2).natDegree ≤ 2 * e.natDegree :=
        (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      omega
    exact uAz6_128 en dl dt dv (W := W) (by omega) (by decide) (by decide)
      bn D da db dd dg dh' dj pa pb pj pk pc pd pg ph' pu' ll rv rw0

end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow32Joint
