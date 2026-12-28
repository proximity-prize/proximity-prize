import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.JointInject67
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.Narrow61Base
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utN
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
local notation "Ix" => Fin 5 ⊕ Fin 2
end
end ProximityPrize.SubmissionBinaryLower.ucG.utN
end
section
set_option maxHeartbeats 4500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ucG.u57
open Polynomial ucw
open scoped Classical BigOperators
noncomputable section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
variable {S:Source K} {p:K[X]}
private def uCoB:uk4.Certificate 6 1 high5:=
 ⟨[elt 0xf8e763e63ef5f761],[elt 0x69fd6010055e9a05],
  by decide,by decide,by decide +kernel,by decide +kernel⟩
local notation "emb" => (algebraMap BF64 K)
local notation "Hi" => linear emb high5
local notation "Lo" => linear emb low5
private theorem uDKs (u:ℕ) (lo:1472<=u) (hi:u<=2432)
 (dv:128∣u) (ne:u≠2048):
 Function.Injective (fun z:Fin (1+1) × Fin (73+1) × Fin (0+1) × Fin (127+1) =>
   z.1.val*16384+z.2.1.val*u+z.2.2.1.val*0+z.2.2.2.val):=by
 have aux (i j i' j' x x' : ℕ) (li : i <= 1) (lxx : x <= 127) (lx : x' <= 127)
     (h : i * 16384 + j * u + x = i' * 16384 + j' * u + x') (li' : i' <= 1) : j <= j' := by
   by_contra! neq
   obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le neq.le
   rw [hv, add_mul] at h
   have sm : v <= 11 := by
     by_contra! bad
     have bound : 12 * 1472 <= v * u := Nat.mul_le_mul bad lo
     omega
   have big : 1 <= v := by omega
   interval_cases v <;> omega
 rintro ⟨i, j, k, x⟩ ⟨i', j', k', x'⟩ eq
 simp only [Nat.mul_zero, add_zero] at eq
 have jj := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have jj' := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw [le_antisymm jj jj'] at eq
 ext <;> dsimp only <;> omega
theorem uAA3 (f:Frame S 128 16384 Hi Lo p) (sep:S.U.Separable)
  (lo:1472<=S.U.natDegree) (hi:S.U.natDegree<=7040)
  (ex:S.U.natDegree=2048 -> S.e.natDegree≠0) :
  ∃ M:ℕ,Witness S M /\ 128*M<=17408+68*S.U.natDegree:=by
 have hd:(Hi).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 by_cases low:S.U.natDegree<=2432
 ·have start:∃ M:ℕ,Witness S M /\ M+304<S.U.natDegree:=by
   by_cases ep:0<S.e.natDegree
   ·let M:=(16447+83*S.U.natDegree)/128
    have cut:Cut S M:=Frame.uv6 emb uCoB f hd ep 1 63 19 83 128 _
     (by decide) (by decide) (by omega) (by decide) (by decide) (by unfold M;omega) (by decide)
    exact ⟨M,f.witness cut,by unfold M;omega⟩
   have ed:S.e.natDegree=0:=by omega
   have ne:S.U.natDegree≠2048:=fun e=>ex e ed
   have cheap:0+max 0 p.natDegree<=19:=by omega
   obtain ⟨u,v⟩:=f.axes ed (T:=S.U.natDegree) (by omega) cheap
   let M:=(16511+73*S.U.natDegree)/128
   have cut:Cut S M:=by
    apply grid u v (flat S) 1 73 0 127 128 _ (by decide) (by rw[f.len] <;> decide)
    ·exact uDKs _ lo low (by omega) ne
    ·unfold M;omega
    ·decide
   exact ⟨M,f.witness cut,by unfold M;omega⟩
  obtain ⟨M,w,room⟩:=start
  let T:=(16688+68*S.U.natDegree)/128
  have v:=f.ujm sep hd w 19 304 68 128 T (by omega) room (by unfold T;omega)
    (by decide) (by decide) (by unfold T;omega) (by decide)
  exact ⟨T,v,by unfold T;omega⟩
 obtain ⟨M,w,room⟩:=f.uA8y sep (by omega) hi
 let T:=(16824+72*S.U.natDegree)/128
 have v:=f.ujm sep hd w 55 440 72 128 T (by omega) (by omega) (by unfold T;omega)
   (by decide) (by decide) (by unfold T;omega) (by decide)
 let B:=(17264+68*S.U.natDegree)/128
 have t:=f.ujm sep hd v 55 880 68 128 B (by omega) (by unfold T;omega) (by unfold B;omega)
   (by decide) (by decide) (by unfold B;omega) (by decide)
 exact ⟨B,t,by unfold B;omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.u57
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {B:ℕ}
theorem probe (no:¬Cut S B) (W:F[X][X]) (wd:W.natDegree<=B)
 (zero:∀ (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R),
    y^S.ℓ=0 -> S.J.eval₂ σ x=0 -> S.U.eval₂ σ x=0 -> IsUnit (S.e.eval₂ σ x) ->
    see σ x y W=0) (i:ℕ):
 (Polynomial.X:F[X])^S.ℓ∣W.coeff i:=by
 apply X_pow_dvd_iff.mpr
 intro k hk
 let T:F[X]:=∑ j∈Finset.range (B+1),C ((W.coeff j).coeff k)*Polynomial.X^j
 have deg:T.natDegree<=B:=by
  unfold T
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];exact Nat.le_of_lt_succ (Finset.mem_range.mp hj))
 have tn:T=0:=by
  by_contra ne
  apply no
  refine ⟨1,by decide,T,ne,by omega,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  let I:=Ideal.span ({((Polynomial.X:R[X])^S.ℓ)}:Set R[X])
  let A:=R[X] ⧸ I
  let q:R[X] →+* A:=Ideal.Quotient.mk I
  let z:R →+* A:=q.comp C
  let τ:F →+* A:=z.comp σ
  let V:R[X]:=∑ j∈Finset.range (B+1), (W.coeff j).map σ*C (x^j)
  have div:(Polynomial.X:R[X])^S.ℓ∣V:=by
   rw[<- Ideal.mem_span_singleton,<- Ideal.Quotient.eq_zero_iff_mem]
   change q V=0
   rcases subsingleton_or_nontrivial A with hs|ht
   ·exact Subsingleton.elim _ _
   letI:Nontrivial A:=ht
   letI:CharP A 2:=charP_of_injective_ringHom τ.injective 2
   have ny:(q Polynomial.X)^S.ℓ=0:=by
    rw[<-map_pow];exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
   have ev (p:F[X]):p.eval₂ τ (z x)=z (p.eval₂ σ x):=by
    have e:eval₂RingHom τ (z x)=z.comp (eval₂RingHom σ x):=by ext <;> simp[τ]
    exact DFunLike.congr_fun e p
   have main:=zero A τ (z x) (q Polynomial.X) ny
     (by rw[ev,hJ,map_zero]) (by rw[ev,hU,map_zero]) (by rw[ev];exact he.map z)
   have inn:eval₂RingHom τ (q Polynomial.X)=q.comp (mapRingHom σ):=by
    ext <;> simp[τ,z]
   have form:W=∑ j∈Finset.range (B+1),C (W.coeff j)*Polynomial.X^j:=
    by simpa only [C_mul_X_pow_eq_monomial] using (as_sum_range' W (B+1) (Nat.lt_succ_of_le wd))
   rw[form] at main
   unfold V
   rw[map_sum] at main ⊢
   apply Eq.trans _ main
   refine Finset.sum_congr rfl fun j _=>?_
   rw[map_mul,map_mul,map_pow (see _ _ _),see_eval,see_X]
   change _=eval₂RingHom τ (q Polynomial.X) _*_
   rw[inn]
   simp [z]
  have co:=X_pow_dvd_iff.mp div k hk
  simp only [V,finsetSum_coeff,coeff_mul_C,coeff_map] at co
  simpa [T] using co
 by_cases e:i<=B
 ·have t:=congrArg (fun p:F[X]=>p.coeff i) tn
  simpa [T,finsetSum_coeff,coeff_C_mul_X_pow,Finset.mem_range,e] using t
 rw[coeff_eq_zero_of_natDegree_lt (show W.natDegree < i by omega),coeff_zero]
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {B k c r D P:ℕ} {h l p:F[X]}
variable {ι:Type} [Fintype ι]
def Test (P:ℕ) (Q₀:ι->F[X]):Prop :=
 ∀ w:ι->F,(Polynomial.X:F[X])^P ∣ ∑i,C (w i)*Q₀ i -> ∀ i,w i=0
theorem via (no:¬Cut S B)
 (W:ι->F[X][X]) (T:ι->F[X]) (d a b:ℕ)
 (wd:∀i,(W i).natDegree<=c) (td:∀i,(T i).natDegree<=d)
 (atShift:∀ (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R),
    y^S.ℓ=0 -> S.J.eval₂ σ x=0 -> S.U.eval₂ σ x=0 -> IsUnit (S.e.eval₂ σ x) ->
    ∀i,(S.e.eval₂ σ x)^a*(eval₂RingHom σ (x+y)) (T i) =
       (S.e.eval₂ σ x)^b*see σ x y (W i))
 (test:Test S.ℓ (fun i=>(W i).coeff c))
 (cheap:c+k<=B) (pos:0<r) (low:r<=S.ℓ)
 (high:d+k<(B+1)*r) (count:(c+k+1)*r<Fintype.card ι*(k+1)):False:=by
 let V (j:ι × Fin (k+1)):=W j.1*(Polynomial.X+C Polynomial.X)^j.2.val
 let Q (j:ι × Fin (k+1)):=T j.1*Polynomial.X^j.2.val
 have sd:((Polynomial.X:F[X][X])+C Polynomial.X).natDegree<=1:=
   natDegree_add_le _ _ |>.trans (max_le natDegree_X.le (by simp))
 have box (j:ι × Fin (k+1)):(V j).natDegree<=c+j.2.val:=
  natDegree_mul_le.trans (Nat.add_le_add (wd _) (by rw[natDegree_pow];simpa using Nat.mul_le_mul_left j.2.val sd))
 have cut (j:ι × Fin (k+1)):(V j).natDegree<=c+k:=(box j).trans (by omega)
 obtain ⟨w,wn,z⟩:=vanish V (c+k) r cut (by simpa only [Fintype.card_prod,Fintype.card_fin] using count)
 let Q₀:=∑j,C (C (w j))*V j
 let R₀:=∑j,C (w j)*Q j
 have sy:Q₀.natDegree<=B:=(natDegree_sum_le_of_forall_le _ _ fun j _=>
    (natDegree_C_mul_le _ _).trans (cut j)).trans cheap
 have ev (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R)
  (nil:y^S.ℓ=0) (hj:S.J.eval₂ σ x=0) (hu:S.U.eval₂ σ x=0) (he:IsUnit (S.e.eval₂ σ x)):
  (S.e.eval₂ σ x)^a*(eval₂RingHom σ (x+y)) R₀=(S.e.eval₂ σ x)^b*see σ x y Q₀:=by
  unfold Q₀ R₀
  rw[map_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  simp only[Q,V,map_mul,map_add,map_pow,see_scalar,see_X,see_eval,eval₂_X]
  simp only [coe_eval₂RingHom,eval₂_C,eval₂_X]
  have h:=atShift R σ x y nil hj hu he j.1
  simp only [coe_eval₂RingHom] at h
  linear_combination σ (w j)*(x+y)^j.2.val*h
 have rz:R₀=0:=by
  by_contra ne
  apply no
  refine ⟨r,pos,R₀,ne,?_,?_⟩
  ·apply lt_of_le_of_lt _ high
   apply natDegree_sum_le_of_forall_le
   intro i _
   refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (Nat.add_le_add (td _) ?_))
   rw[natDegree_X_pow];omega
  intro R _ _ σ x y nil hj hu he
  apply (he.pow a).mul_right_inj.mp
  rw[mul_zero,ev R σ x y (pow_eq_zero_of_le low nil) hj hu he,see_zero σ x y r nil Q₀ z,mul_zero]
 have vanishY (n:ℕ): (Polynomial.X:F[X])^S.ℓ∣Q₀.coeff n:=by
  apply probe no Q₀ sy _ n
  intro R _ _ σ x y nil hj hu he
  apply (he.pow b).mul_right_inj.mp
  rw[mul_zero,<-ev R σ x y nil hj hu he,rz,map_zero,mul_zero]
 have all (t:Fin (k+1)) (up:∀i:ι,∀u:Fin (k+1),t.val<u.val->w (i,u)=0):
    ∀i,w (i,t)=0:=by
  have eq:Q₀.coeff (c+t.val)=∑i:ι,C (w (i,t))*(W i).coeff c:=by
   unfold Q₀
   rw[Fintype.sum_prod_type,finsetSum_coeff]
   refine Finset.sum_congr rfl fun i _=>?_
   rw[finsetSum_coeff,Finset.sum_eq_single t]
   ·rw[coeff_C_mul]
    unfold V
    rw[coeff_mul_add_eq_of_natDegree_le (wd i) (by rw[natDegree_pow];simpa using Nat.mul_le_mul_left t.val sd)]
    have q:=coeff_pow_of_natDegree_le (m:=t.val) sd
    simp at q
    dsimp only
    rw[q,mul_one]
   ·intro u _ ne
    rw[coeff_C_mul]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with l|g
    ·rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (box (i,u)) (by dsimp;omega)),mul_zero]
    rw[up i u g,map_zero,zero_mul]
   simp
  exact test (fun i=>w (i,t)) (eq ▸ vanishY _)
 apply wn
 funext ⟨i,t⟩
 change w (i,t)=0
 suffices ∀u:Fin (k+1),∀i,w (i,u)=0 from this t i
 have step (n:ℕ) (u:Fin (k+1)) (lt:k < u.val+n):∀i,w (i,u)=0:=by
  induction n generalizing u with
  | zero=>omega
  | succ n ih=>exact all u fun i v h=>ih v (by omega) i
 exact fun u=>step (k+1) u (by omega)
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {D P B:ℕ} {h l p:F[X]}
abbrev Ix:=Fin 3 × Fin 4
def shape (h l:F[X]) (a b:F) (i:Ix):F[X]:=
  C a^(2-i.1.val)*(C a*h-C b)^i.1.val*l^i.2.val
theorem smallLayer (f:Frame S P D h l p) (hd:h.natDegree=D)
 (bound:p.natDegree<=S.e.natDegree)
 (rank:∀a b:F,a≠0->Test P (shape h l a b)) (k r:ℕ)
 (cheap:2*S.e.natDegree+k<=B) (pos:0<r) (low:r<=P)
 (high:2*D+3*S.U.natDegree+k<(B+1)*r)
 (count:(2*S.e.natDegree+k+1)*r<12*(k+1)):Cut S B:=by
 by_contra no
 let c:=S.e.natDegree
 let v:=S.e^S.ℓ
 let t:=here S.e*C h-here p
 let W (i:Ix):F[X][X]:=here S.e^(2-i.1.val)*t^i.1.val*C (l^i.2.val)
 let T (i:Ix):F[X]:=h^i.1.val*(S.U^i.2.val*v^(3-i.2.val))
 have td:t.natDegree<=c:=by
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_mul_C_le _ _).trans (here_deg _)) ((here_deg p).trans bound)
 have ed:(here S.e).natDegree<=c:=here_deg _
 have sum2 (i:Ix):(2-i.1.val)*c+i.1.val*c=2*c:=by
  rw[<-add_mul,Nat.sub_add_cancel (by omega)]
 apply via (c:=2*c) no W T (2*D+3*S.U.natDegree) 2 (3*S.ℓ) _ _ _ _ cheap pos
    (by rw[f.len];exact low) high (by simpa [Ix] using count)
 ·intro i
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw[natDegree_pow,natDegree_pow,<-sum2 i]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ed) (Nat.mul_le_mul_left _ td)
 ·intro i
  have vd:v.natDegree<=S.U.natDegree:=by
   unfold v
   rw[natDegree_pow,f.len,f.top];omega
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_mul_le.trans ?_))
  ·rw[natDegree_pow,hd];exact Nat.mul_le_mul_right _ (by omega)
  rw[natDegree_pow,natDegree_pow]
  refine (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ vd)).trans ?_
  rw[<-add_mul,Nat.add_sub_of_le (by omega)]
 ·intro R _ _ σ x y nil hj hu he i
  have ej:(S.e.eval₂ σ x)*((eval₂RingHom σ (x+y)) h)=see σ x y t:=by
   rw[f.ej,eval₂_add,eval₂_mul] at hj
   rw[coe_eval₂RingHom,f.high R σ x y]
   unfold t
   rw[map_sub,map_mul,see_here,see_eval,see_here]
   linear_combination hj
  obtain ⟨j,hj'⟩:=f.pow
  have np:=nil
  rw[f.len,hj'] at np
  have ev:(eval₂RingHom σ (x+y)) v=(S.e.eval₂ σ x)^S.ℓ:=by
   unfold v
   rw[map_pow,f.len,hj',coe_eval₂RingHom,step_pow σ x y j np]
  have eu:(eval₂RingHom σ (x+y)) S.U=(S.e.eval₂ σ x)^S.ℓ*l.eval₂ σ y:=by
   rw[f.eu,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.len,hj'] at hu
   rw[f.eu,map_add,map_mul,map_pow,map_pow,f.len,hj']
   simp only[coe_eval₂RingHom,step_pow σ x y j np,f.low R σ x y]
   linear_combination hu
  unfold T W
  rw[map_mul,map_pow,map_mul,map_pow,map_pow,ev,eu,map_mul,map_mul,map_pow,map_pow,
    see_here,see_eval,eval₂_pow,<-ej]
  have te:(S.e.eval₂ σ x)^(2-i.1.val)*(S.e.eval₂ σ x)^i.1.val=(S.e.eval₂ σ x)^2:=by
   rw[<-pow_add,Nat.sub_add_cancel (by omega)]
  have tu:((S.e.eval₂ σ x)^S.ℓ)^i.2.val*((S.e.eval₂ σ x)^S.ℓ)^(3-i.2.val)=(S.e.eval₂ σ x)^(3*S.ℓ):=by
   rw[<-pow_add,Nat.add_sub_of_le (by omega),pow_mul']
  rw[mul_pow,mul_pow,<-te,<-tu]
  ring
 ·rw[f.len]
  have top:(fun i:Ix=>(W i).coeff (2*c))=shape h l (S.e.coeff c) (p.coeff c):=by
   funext i
   unfold W shape
   rw[coeff_mul_C,<-sum2 i,coeff_mul_add_eq_of_natDegree_le
    (natDegree_pow_le_of_le _ ed) (natDegree_pow_le_of_le _ td),
    coeff_pow_of_natDegree_le ed,coeff_pow_of_natDegree_le td]
   simp[t,here,coeff_sub,coeff_mul_C,coeff_map]
  rw[top]
  exact rank _ _ (leadingCoeff_ne_zero.mpr f.en)
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def inv6 : List BF64:=[elt 0x48a4047e46666636,elt 0x40fa328e0d10357d,elt 0xac63674d30af6f77,
  elt 0x482481b30ee0b8be,elt 0x158cebefcd56f2e1]
def alpha6 : List BF64:=[elt 0x61676cd048662c84,elt 0xdecbc052e5760cd,elt 0xbba0fde5763a81fe,
  elt 0xd96150d82c4e65ed,elt 0xf26559936daab658]
theorem uBct : (mix (low6.take 5) inv6).take 5 = [1,0,0,0,0] :=by decide +kernel
theorem uBcs : (mix (high6.take 5) inv6).take 5 = alpha6 :=by decide +kernel
variable {R:Type} [CommRing R] [CharP R 2]
theorem uApN (ι:BF64 →+* R) (xs:List BF64) : leval ι xs 0=0:=by
 induction xs with
 | nil=>rfl
 | cons c cs ih=>simp[leval,ih]
theorem uBPk (ι:BF64 →+* R) (xs:List BF64) (n:ℕ) (y:R) (nil:y^(2^n)=0):
 leval ι xs y=leval ι (xs.take n) y:=by
 induction n generalizing y xs with
 | zero=>simp only [pow_zero,pow_one] at nil;rw[nil,uApN,uApN]
 | succ n ih=>
   cases xs with
   | nil=>rfl
   | cons c cs=>
    rw[List.take_succ_cons,leval,leval,ih cs (y^2) (by rwa[<-pow_mul,<-pow_succ'])]
theorem nil72 (ι:BF64 →+* R) (xs:List BF64) (y:R) (nil:y^32=0):
 (leval ι xs y)^32=0:=by
 induction xs generalizing y with
 | nil=>simp[leval]
 | cons c cs ih=>
  rw[leval,show 32=2^5 by decide,add_pow_char_pow,show (2:ℕ)^5=32 by decide,mul_pow,nil,
    ih (y^2) (by rw[<-pow_mul,mul_comm,pow_mul,nil,zero_pow (by decide)])]
  simp
theorem uArO (ι:BF64 →+* R) (y:R) (nil:y^32=0):
 leval ι low6 (leval ι inv6 y)=y /\
 leval ι high6 (leval ι inv6 y)=leval ι alpha6 y:=by
 have step (s:List BF64):leval ι s (leval ι inv6 y)=leval ι ((mix (s.take 5) inv6).take 5) y:=by
  rw[uBPk ι s 5 _ (nil72 ι _ _ nil),<-mix_val]
  exact uBPk _ _ _ _ nil
 rw[step,step high6,uBct,uBcs]
 simp [leval]
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem move72 (η:BF64 →+* F) (a b:F) (w:Ix->F)
 (dv:(Polynomial.X:F[X])^256∣∑i,C (w i)*shape (linear η high6) (linear η low6) a b i):
 (Polynomial.X:F[X])^32∣∑i,C (w i)*shape (linear η alpha6) Polynomial.X a b i:=by
 let I:=Ideal.span ({((Polynomial.X:F[X])^32)}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 let z:F →+* A:=q.comp C
 rw[<- Ideal.mem_span_singleton,<- Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 letI:CharP A 2:=charP_of_injective_ringHom z.injective 2
 let y:=q Polynomial.X
 let τ:=z.comp η
 let x:=leval τ inv6 y
 have ny:y^32=0:=by
  unfold y
  rw[<-map_pow];exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have nx:x^256=0:=by
  rw[show 256=32*8 by decide,pow_mul,nil72 _ _ _ ny,zero_pow (by decide)]
 let ρ:=eval₂RingHom z x
 have lo:ρ (linear η low6)=q Polynomial.X:=by
  rw[show ρ (linear η low6)=(linear η low6).eval₂ z x from rfl,u0T]
  exact (uArO τ _ ny).1
 have hi:ρ (linear η high6)=q (linear η alpha6):=by
  have ph:eval₂RingHom z y=q:=by ext <;> simp[z,y]
  conv => rhs;rw[<-ph]
  simp only[ρ,coe_eval₂RingHom,u0T]
  exact (uArO τ _ ny).2
 have cc (a:F):ρ (C a)=q (C a):=by simp[ρ,z]
 obtain ⟨g,hg⟩:=dv
 have s:=congrArg ρ hg
 rw[map_mul,map_pow,show ρ Polynomial.X=x by simp[ρ],nx,zero_mul] at s
 simpa only [shape,map_sum,map_mul,map_sub,map_pow,lo,hi,cc] using s
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem uCPe (η:BF64 →+* F) (xs:List BF64) (n:ℕ) (hn:n=3 \/ n=4)
 (j t:Fin 4): (linear η xs).coeff (2^n+j.val-t.val)=
  if t=j then η (atIndex xs n) else 0:=by
 split
 ·subst t
  rw[Nat.add_sub_cancel,uek]
 by_contra ne
 obtain ⟨k,hk⟩:=usv η xs _ ne
 obtain h|h:=lt_or_ge k 5
 ·interval_cases k <;> rcases hn with rfl|rfl <;> simp at hk <;> omega
 ·have big:2^5<=(2:ℕ)^k:=Nat.pow_le_pow_right (by decide) h
  rcases hn with rfl|rfl <;> norm_num at hk big <;> omega
theorem row72 (η:BF64 →+* F) (xs:List BF64) (a b:F) (w:Ix->F) (n:ℕ) (hn:n=3 \/ n=4)
 (j:Fin 4) (an:a≠0)
 (dv:(Polynomial.X:F[X])^32∣∑i,C (w i)*shape (linear η xs) Polynomial.X a b i):
 w (1,j)*η (atIndex xs n)+w (2,j)*η (atIndex (shift 1 xs) n)=0:=by
 let m:=2^n+j.val
 have z:=X_pow_dvd_iff.mp dv m (by unfold m;rcases hn with rfl|rfl <;> norm_num <;> omega)
 have big (t:Fin 4):t.val<m:=by unfold m;rcases hn with rfl|rfl <;> norm_num <;> omega
 let W (t:Fin 4):=(∑i:Fin 3,C (w (i,t))*shape (linear η xs) Polynomial.X a b (i,t))
 have one (t:Fin 4): (W t).coeff m=if t=j then
    a^2*(w (1,j)*η (atIndex xs n)+w (2,j)*η (atIndex (shift 1 xs) n)) else 0:=by
  have tt:m-t.val≠0:=by have:=big t;omega
  simp only[W,Fin.sum_univ_three,shape,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 from rfl,
   Nat.sub_zero,show 2-1=1 by decide,show 2-2=0 by decide,pow_zero,pow_one,mul_one,one_mul,
   sub_pow_char,mul_pow,<-map_pow C,show (linear η xs)^2=linear η (shift 1 xs) from ujc η 1 xs,
   coeff_add,coeff_C_mul,coeff_mul_X_pow',if_pos (big t).le,coeff_sub,coeff_C,if_neg tt]
  simp only [m,uCPe η _ _ hn]
  split <;> subst_vars <;> ring
 rw[Fintype.sum_prod_type,Finset.sum_comm] at z
 change (∑t:Fin 4,W t).coeff m=0 at z
 rw[finsetSum_coeff] at z
 simp_rw[one] at z
 simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true] at z
 exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ an)
theorem rank72 (η:BF64 →+* F) (a b:F) (an:a≠0):
 Test 256 (shape (linear η high6) (linear η low6) a b):=by
 intro w dv
 have z:=move72 η a b w dv
 let c:=η (atIndex alpha6 3)
 let d:=η (atIndex alpha6 4)
 let e:=η (atIndex (shift 1 alpha6) 3)
 let f:=η (atIndex (shift 1 alpha6) 4)
 have de:c*f-d*e≠0:=by
  apply sub_ne_zero.mpr
  unfold c d e f
  rw[<-map_mul,<-map_mul]
  apply η.injective.ne
  decide +kernel
 have sol (j:Fin 4):w (1,j)=0 /\ w (2,j)=0:=by
  have s:w (1,j)*c+w (2,j)*e=0:=row72 η _ a b w 3 (Or.inl rfl) j an z
  have t:w (1,j)*d+w (2,j)*f=0:=row72 η _ a b w 4 (Or.inr rfl) j an z
  constructor
  ·apply (mul_eq_zero.mp (show (c*f-d*e)*w (1,j)=0 by linear_combination f*s-e*t)).resolve_left de
  ·apply (mul_eq_zero.mp (show (c*f-d*e)*w (2,j)=0 by linear_combination c*t-d*s)).resolve_left de
 rintro ⟨i,j⟩
 fin_cases i
 ·have cj:=X_pow_dvd_iff.mp z j.val (by omega)
  have van1 (t:Fin 4):w (1,t)=0:=(sol t).1
  have van2 (t:Fin 4):w (2,t)=0:=(sol t).2
  rw[Fintype.sum_prod_type,Fin.sum_univ_three] at cj
  simp only [van1,van2,map_zero,zero_mul,Finset.sum_const_zero,add_zero,shape,Fin.val_zero,
    Nat.sub_zero,pow_zero,mul_one,<-map_pow C,finsetSum_coeff,coeff_C_mul,coeff_X_pow] at cj
  simp only [Fin.val_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at cj
  exact (mul_eq_zero.mp cj).resolve_right (pow_ne_zero _ an)
 ·exact (sol j).1
 ·exact (sol j).2
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem rect72 {a b c d A B C D T U:ℕ} (u:Axis S a b c d T) (v:Axis S A B C D U)
 (m n k r M j q:ℕ) (t:T=2^j*(k+1)) (t':U=q*(k+1)) (odd:Odd q) (small:n<2^j)
 (rp:0<r) (rl:r<=S.ℓ) (high:m*(d+T)+n*(D+U)+k<(M+1)*r)
 (count:(m*c+n*C+k+1)*r<(m+1)*(n+1)*(k+1)):Cut S M:=by
 apply grid u v (flat S) m n 0 k r M rp rl _ (by simpa using high) (by simpa using count)
 rintro ⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
 simp only [t,t',mul_zero,add_zero,<-mul_assoc,<-add_mul] at eq
 have ex:=congrArg (fun b:ℕ=>b%(k+1)) eq
 rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at ex
 rw[ex] at eq
 replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<k+1 by omega) (Nat.add_right_cancel eq)
 have code:l.val*q ≡ l'.val*q [MOD 2^j]:=by
  have e:=congrArg (fun b:ℕ=>b%(2^j)) eq
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at e
  exact e
 have ll:=Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
   ((Nat.coprime_two_left.mpr odd).pow_left j) code) (by omega) (by omega)
 rw[ll] at eq
 have ii:=Nat.eq_of_mul_eq_mul_right (by positivity:0<2^j) (Nat.add_right_cancel eq)
 ext <;> dsimp only <;> omega
theorem axes72 (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192)
 (s c:ℕ) (pd:p.natDegree=S.e.natDegree+s) (sp:0<s) (cc:p.natDegree<=c):
 Axis S 1 0 c 0 8192 /\ Axis S 0 256 0 (256*S.e.natDegree) (256*s):=by
 obtain ⟨a,b⟩:=f.u4e hd (by decide) c (by omega)
 have hn:h≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 exact ⟨⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨h,hn,hd,b⟩⟩,
    (f.axes rfl (T:=256*s) (c:=S.e.natDegree+c) (by omega) (by omega)).2⟩
theorem uAi8 (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192)
 (s:ℕ) (pd:p.natDegree=S.e.natDegree+s) (sp:0<s)
 (lower:27<=p.natDegree) (ne:¬16∣s) (cc:p.natDegree<=52):
 Cut S ((20480+3*S.U.natDegree)/11):=by
 obtain ⟨u,v⟩:=axes72 f hd s 52 pd sp cc
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 by_cases g:¬2∣s
 ·exact rect72 u v 12 31 255 121 _ 5 s rfl (by omega) (by use s/2;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases g':¬4∣s
 ·exact rect72 u v 14 15 511 99 _ 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases g'':¬8∣s
 ·exact rect72 u v 16 7 1023 75 _ 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
 exact rect72 u v 13 3 2047 42 _ 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide)
    (by decide) (by rw[f.len];decide) (by omega) (by decide)
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
