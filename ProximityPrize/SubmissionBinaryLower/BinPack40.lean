import ProximityPrize.SubmissionBinaryLower.LevelBalance71
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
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
 ⟨[elt 17935413881576224609],[elt 7637366165016058373],
  by decide,by decide,by decide +kernel,by decide +kernel⟩
local notation "emb" => (algebraMap BF64 K)
local notation "Hi" => linear emb high5
local notation "Lo" => linear emb low5
private theorem uDKs (u:ℕ) (lo:1472≤u) (hi:u≤2432)
 (dv:128∣u) (ne:u≠2048):
 Function.Injective (fun z:Fin (1+1) × Fin (73+1) × Fin (0+1) × Fin (127+1) =>
   z.1.val*16384+z.2.1.val*u+z.2.2.1.val*0+z.2.2.2.val):=by
 have aux (i j i' j' x x' : ℕ) (li : i ≤ 1) (lxx : x ≤ 127) (lx : x' ≤ 127)
     (h : i * 16384 + j * u + x = i' * 16384 + j' * u + x') (li' : i' ≤ 1) : j ≤ j' := by
   by_contra! neq
   obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le neq.le
   rw [hv, add_mul] at h
   have sm : v ≤ 11 := by
     by_contra! bad
     have bound : 12 * 1472 ≤ v * u := Nat.mul_le_mul bad lo
     omega
   have big : 1 ≤ v := by omega
   interval_cases v <;> omega
 rintro ⟨i, j, k, x⟩ ⟨i', j', k', x'⟩ eq
 simp only [Nat.mul_zero, add_zero] at eq
 have jj := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have jj' := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw [le_antisymm jj jj'] at eq
 ext <;> dsimp only <;> omega

theorem uAA3 (f:Frame S 128 16384 Hi Lo p) (sep:S.U.Separable)
  (lo:1472≤S.U.natDegree) (hi:S.U.natDegree≤7040)
  (ex:S.U.natDegree=2048 → S.e.natDegree≠0) :
  ∃ M:ℕ,Witness S M ∧ 128*M≤17408+68*S.U.natDegree:=by
 have hd:(Hi).natDegree=16384:=udv emb high5 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 by_cases low:S.U.natDegree≤2432
 ·have start:∃ M:ℕ,Witness S M ∧ M+304<S.U.natDegree:=by
   by_cases ep:0<S.e.natDegree
   ·let M:=(16447+83*S.U.natDegree)/128
    have cut:Cut S M:=Frame.uv6 emb uCoB f hd ep 1 63 19 83 128 _
     (by decide) (by decide) (by omega) (by decide) (by decide) (by unfold M;omega) (by decide)
    exact ⟨M,f.witness cut,by unfold M;omega⟩
   have ed:S.e.natDegree=0:=by omega
   have ne:S.U.natDegree≠2048:=fun e=>ex e ed
   have cheap:0+max 0 p.natDegree≤19:=by omega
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
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {B:ℕ}
-- A low degree identity on all the joint jets extends coefficient by
-- coefficient to the entire line. Otherwise a single coefficient
-- already gives a witness with multiplicity one.
theorem probe (no:¬Cut S B) (W:F[X][X]) (wd:W.natDegree≤B)
 (zero:∀ (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R),
    y^S.ℓ=0 → S.J.eval₂ σ x=0 → S.U.eval₂ σ x=0 → IsUnit (S.e.eval₂ σ x) →
    see σ x y W=0) (i:ℕ):
 (Polynomial.X:F[X])^S.ℓ∣W.coeff i:=by
 apply X_pow_dvd_iff.mpr
 intro k hk
 let T:F[X]:=∑ j∈Finset.range (B+1),C ((W.coeff j).coeff k)*Polynomial.X^j
 have deg:T.natDegree≤B:=by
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
   rw[← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
   change q V=0
   rcases subsingleton_or_nontrivial A with hs|ht
   ·exact Subsingleton.elim _ _
   letI:Nontrivial A:=ht
   letI:CharP A 2:=charP_of_injective_ringHom τ.injective 2
   have ny:(q Polynomial.X)^S.ℓ=0:=by
    rw[←map_pow];exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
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
 by_cases e:i≤B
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
def Test (P:ℕ) (Q₀:ι→F[X]):Prop :=
 ∀ w:ι→F,(Polynomial.X:F[X])^P ∣ ∑i,C (w i)*Q₀ i → ∀ i,w i=0
theorem via (no:¬Cut S B)
 (W:ι→F[X][X]) (T:ι→F[X]) (d a b:ℕ)
 (wd:∀i,(W i).natDegree≤c) (td:∀i,(T i).natDegree≤d)
 (atShift:∀ (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R),
    y^S.ℓ=0 → S.J.eval₂ σ x=0 → S.U.eval₂ σ x=0 → IsUnit (S.e.eval₂ σ x) →
    ∀i,(S.e.eval₂ σ x)^a*(eval₂RingHom σ (x+y)) (T i) =
       (S.e.eval₂ σ x)^b*see σ x y (W i))
 (test:Test S.ℓ (fun i=>(W i).coeff c))
 (cheap:c+k≤B) (pos:0<r) (low:r≤S.ℓ)
 (high:d+k<(B+1)*r) (count:(c+k+1)*r<Fintype.card ι*(k+1)):False:=by
 let V (j:ι × Fin (k+1)):=W j.1*(Polynomial.X+C Polynomial.X)^j.2.val
 let Q (j:ι × Fin (k+1)):=T j.1*Polynomial.X^j.2.val
 have sd:((Polynomial.X:F[X][X])+C Polynomial.X).natDegree≤1:=
   natDegree_add_le _ _ |>.trans (max_le natDegree_X.le (by simp))
 have box (j:ι × Fin (k+1)):(V j).natDegree≤c+j.2.val:=
  natDegree_mul_le.trans (Nat.add_le_add (wd _) (by rw[natDegree_pow];simpa using Nat.mul_le_mul_left j.2.val sd))
 have cut (j:ι × Fin (k+1)):(V j).natDegree≤c+k:=(box j).trans (by omega)
 obtain ⟨w,wn,z⟩:=vanish V (c+k) r cut (by simpa only [Fintype.card_prod,Fintype.card_fin] using count)
 let Q₀:=∑j,C (C (w j))*V j
 let R₀:=∑j,C (w j)*Q j
 have sy:Q₀.natDegree≤B:=(natDegree_sum_le_of_forall_le _ _ fun j _=>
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
  rw[mul_zero,←ev R σ x y nil hj hu he,rz,map_zero,mul_zero]
 have all (t:Fin (k+1)) (up:∀i:ι,∀u:Fin (k+1),t.val<u.val→w (i,u)=0):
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
end
