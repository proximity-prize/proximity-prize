import ProximityPrize.SubmissionLower.Fees2421
import ProximityPrize.SubmissionLower.PoleFamily2421
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

section Pack
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Koala6971.TrimBank.Window2421.PoleLift
noncomputable section
open scoped BigOperators
open MvPolynomial PoleBlock2421
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

def extend (K : Type) [Field K] [Algebra K R] (t A D E : R) (s h : ℕ) :
    (ℕ × ℕ → K) →ₗ[K] R where
  toFun f := ∑ i ∈ Finset.range (h+1), ∑ j ∈ Finset.range (h+1),
    f (i,j) • (t^(s+h+i+2*j)*A^(h-i-j)*D^i*E^j)
  map_add' f g := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r f := by simp only [Pi.smul_apply,smul_eq_mul,smul_smul,RingHom.id_apply,Finset.smul_sum]

def readMap (K : Type) [Field K] (d : ℕ) : Plane K →ₗ[K] (ℕ × ℕ → K) where
  toFun := readLow K d
  map_add' f g := by ext ij; simp [readLow,apply_ite (fun a : K => a),ite_add_zero]
  map_smul' r f := by ext ij; simp [readLow,smul_ite]

private theorem powEq (i j a b : ℕ) : powExp i j = powExp a b ↔ i=a ∧ j=b := by
  constructor
  · intro h
    have h₀ := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
    have h₁ := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
    simp [powExp] at h₀ h₁
    exact ⟨h₀,h₁⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem vanish {t : R} (ht : t^9047=0) {m : ℕ} (hm : 9047 ≤ m) : t^m=0 := by
  rw [← Nat.add_sub_of_le hm,pow_add,ht,zero_mul]

theorem read_mono (K : Type) [Field K] [Algebra K R]
    (t A D E : R) (ht : t^9047=0) (s h i j : ℕ) (hij : i+j ≤ h) :
    extend K t A D E s h (readMap K (9047-s-h) (X 0 ^ i * X 1 ^ j)) =
    t^(s+h+i+2*j)*A^(h-i-j)*D^i*E^j := by
  have hc (a b : ℕ) :
      readMap K (9047-s-h) (X 0 ^ i * X 1 ^ j) (a,b) =
      if a=i ∧ b=j ∧ i+2*j < 9047-s-h then 1 else 0 := by
    change readLow _ _ _ _ = _
    simp only [readLow, X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial]
    change (if a+2*b < 9047-s-h then (if powExp i j=powExp a b then _ else _) else _) = _
    simp only [powEq]
    split_ifs <;> first | rfl | exfalso; omega
  change (∑ a ∈ Finset.range (h+1), ∑ b ∈ Finset.range (h+1),
    readMap _ _ _ (a,b) • _) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · rw [hc]
      split_ifs with hlim
      · simp
      · rw [zero_smul,vanish ht (show 9047 ≤ s+h+i+2*j by omega),zero_mul,zero_mul,zero_mul]
    · intro b _ hb
      simp [hc,hb]
  · intro a _ ha
    simp [hc,ha]

theorem read_pair (K : Type) [Field K] [Algebra K R]
    (t A D E : R) (ht : t^9047=0) (s h b c : ℕ) (hk : b+c ≤ h) :
    extend K t A D E s h
      (readLow K (9047-s-h) ((1+X 0)^b * (X 0 + X 1)^c)) =
    t^(s+h)*A^(h-b-c)*(A+t*D)^b*(t*D+t^2*E)^c := by
  let F := (extend K t A D E s h).comp (readMap K (9047-s-h))
  change F ((1+X 0)^b * (X 0 + X 1)^c) = _
  rw [add_comm 1 (X 0 : Plane K),add_comm A (t*D)]
  simp only [add_pow, Finset.sum_mul, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi hj
  have he :
      (X 0 : Plane K)^i*1^(b-i)*(b.choose i : Plane K) *
        (X 0 ^ j * X 1 ^ (c-j) * (c.choose j : Plane K)) =
        (b.choose i) • ((c.choose j) •
          ((X 0 : Plane K)^(i+j)*X 1^(c-j))) := by
    rw [nsmul_eq_mul,nsmul_eq_mul,pow_add]
    ring
  rw [he,map_nsmul,map_nsmul]
  change _ • (_ • (extend K t A D E s h (readMap K _ _))) = _
  rw [read_mono K t A D E ht s h (i+j) (c-j) (by omega)]
  rw [nsmul_eq_mul,nsmul_eq_mul]
  have ex : h-(i+j)-(c-j) = h-b-c+(b-i) := by omega
  have et : s+h+(i+j)+2*(c-j) = (s+h)+i+j+2*(c-j) := by omega
  rw [ex, et]
  simp only [pow_add, mul_pow,pow_mul]
  ring

end
end Koala6971.TrimBank.Window2421.PoleLift
end Pack

section Pack
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
namespace Koala6971.TrimBank.Window2421.PoleLift
noncomputable section
open scoped BigOperators
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

def Priced (W : Submodule K R) (m : ℕ) :=
  Module.Finite K W ∧ Module.finrank K W ≤ m

theorem Priced.add {W U : Submodule K R} {m n : ℕ}
    (h : Priced W m) (i : Priced U n) : Priced (W ⊔ U) (m+n) := by
  obtain ⟨hW,h₁⟩ := h
  obtain ⟨hU,h₂⟩ := i
  letI := hW
  letI := hU
  exact ⟨inferInstance,(Submodule.finrank_add_le_finrank_add_finrank W U).trans
    (Nat.add_le_add h₁ h₂)⟩

theorem Priced.total (s : Finset ℕ) (V : ℕ → Submodule K R) (m : ℕ → ℕ)
    (h : ∀ i, Priced (V i) (m i)) :
    Priced (s.sup V) (∑ i ∈ s,m i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,Finset.sum_empty]
    exact ⟨inferInstance,by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sup_insert,Finset.sum_insert ha]
    exact (h a).add ih

theorem pricedSpan (K : Type) [Field K] [Algebra K R] {ι : Type} [Fintype ι] (f : ι → R) :
    Priced (Submodule.span K (Set.range f)) (Fintype.card ι) := by
  exact ⟨Module.Finite.span_of_finite K (Set.finite_range f),finrank_range_le_card (R:=K) f⟩

theorem Priced.down {V W : Submodule K R} {m : ℕ}
    (p : Priced V m) (h : W ≤ V) : Priced W m := by
  obtain ⟨hV,h₁⟩ := p
  letI := hV
  exact ⟨Submodule.finiteDimensional_of_le h, (Submodule.finrank_mono h).trans h₁⟩

theorem Priced.weak {W : Submodule K R} {m n : ℕ}
    (p : Priced W m) (h : m ≤ n) : Priced W n := ⟨p.1,p.2.trans h⟩

end
end Koala6971.TrimBank.Window2421.PoleLift
end Pack

section Pack
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Koala6971.TrimBank.Window2421.PoleLift
noncomputable section
open scoped BigOperators
open PoleBlock2421 Fees
variable {R : Type} [CommRing R]
variable (K : Type) [Field K] [Algebra K R]

def split (t Z A D E : R) (n s h b c : ℕ) :=
  Z^(n-U n)*(Z+t*A)^(U n-h)*
    (t^(s+h)*A^(h-b-c)*(A+t*D)^b*(t*D+t^2*E)^c)

def slot (t Z A D E : R) (n i q k c : ℕ) :=
  t^i*Z^(n-q)*(Z+t*A)^(q-k)*(A+t*D)^(k-c)*(D+t*E)^c

variable (t Z A D E : R)
def high (n C s h : ℕ) : Submodule K R :=
  Submodule.map
    ((LinearMap.mulLeft K (Z^(n-U n)*(Z+t*A)^(U n-h))).comp (extend K t A D E s h))
    (Submodule.span K (vectors K 1129 h (L h n C) (9047-s-h)))

theorem high_price (n C s h : ℕ) :
    Priced (high K t Z A D E n C s h)
      (charge 1129 h (L h n C) (9047-s-h)) := by
  letI := block_finite K 1129 h (L h n C) (9047-s-h)
  unfold high
  exact ⟨Module.Finite.map _ _, (Submodule.finrank_map_le _ _).trans
    (block_bound K _ _ _ _)⟩

theorem split_mem (ht : t^9047=0) {n C s h b c : ℕ}
    (hl : L h n C ≤ b+c) (hb : b+c ≤ h) (hj : b+2*c ≤ 2258) :
    split t Z A D E n s h b c ∈ high K t Z A D E n C s h := by
  let p := readLow K (9047-s-h)
    ((1+MvPolynomial.X 0)^b * (MvPolynomial.X 0+MvPolynomial.X 1)^c)
  refine Submodule.mem_map.mpr ⟨p,Submodule.subset_span ⟨b,c,hl,hb,hj,rfl⟩,?_⟩
  change Z^(n-U n)*(Z+t*A)^(U n-h)*extend K t A D E s h p = _
  unfold p split
  rw [read_pair K t A D E ht _ _ _ _ hb]

def lowCol (n C s k c : ℕ) (p : Fin (min (width k n C) (6789-s-k))) : R :=
  if width k n C ≤ 6789-s-k then
    slot t Z A D E n (s+k+c) (bot k n C+p.val) k c
  else
    split t Z A D E n s (k+p.val) (k-c) c

def low (n C s k c : ℕ) : Submodule K R :=
  Submodule.span K (Set.range (lowCol t Z A D E n C s k c))

theorem low_price (n C s k c : ℕ) :
    Priced (low K t Z A D E n C s k c) (min (width k n C) (6789-s-k)) := by
  simpa only [low,Fintype.card_fin] using (pricedSpan K (lowCol t Z A D E n C s k c))

def posCol (n C k c : ℕ) (p : Fin (width k n C) × Fin (k+c)) : R :=
  slot t Z A D E n p.2.val (bot k n C+p.1.val) k c

def pos (n C k c : ℕ) : Submodule K R :=
  Submodule.span K (Set.range (posCol t Z A D E n C k c))

theorem pos_price (n C k c : ℕ) :
    Priced (pos K t Z A D E n C k c) (width k n C*(k+c)) := by
  simpa only [pos,Fintype.card_prod,Fintype.card_fin] using (pricedSpan K (posCol t Z A D E n C k c))

def both (n C s : ℕ) : Submodule K R :=
  ((Finset.range 2259).sup fun k =>
      (Finset.range (min k (2258-k)+1)).sup (low K t Z A D E n C s k)) ⊔
   ((Finset.Icc (6789-s) (U n)).sup (high K t Z A D E n C s))

theorem both_price (n C s : ℕ) :
    Priced (both K t Z A D E n C s)
      (lowCharge n C s + highCharge n C s) := by
  unfold both lowCharge highCharge
  apply Priced.add
  · apply Priced.total; intro k
    exact Priced.total _ _ _ (low_price K t Z A D E n C s k)
  · exact Priced.total _ _ _ (high_price K t Z A D E n C s)

def piece (n C : ℕ) : Submodule K R :=
  ((Finset.range 2259).sup fun k =>
    (Finset.range (min k (2258-k)+1)).sup (pos K t Z A D E n C k)) ⊔
    ((Finset.range 9047).sup (both K t Z A D E n C))

theorem piece_price (n C : ℕ) :
    Priced (piece K t Z A D E n C)
      (posCharge n C + ∑ s ∈ Finset.range 9047,(lowCharge n C s + highCharge n C s)) := by
  unfold piece posCharge
  apply Priced.add
  · apply Priced.total; intro k
    exact Priced.total _ _ _ (pos_price K t Z A D E n C k)
  · exact Priced.total _ _ _ (both_price K t Z A D E n C)

end
end Koala6971.TrimBank.Window2421.PoleLift
end Pack

section Pack
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
namespace Koala6971.TrimBank.Window2421.PoleLift
noncomputable section
open scoped BigOperators
open Fees
variable {R : Type} [CommRing R]
variable (K : Type) [Field K] [Algebra K R]
variable (t Z A D E : R)

theorem expand_slot {n s q k c : ℕ} (h₁ : c ≤ k) (h₂ : k ≤ q) (h₃ : q ≤ U n) :
    slot t Z A D E n (s+k+c) q k c =
      ∑ r ∈ Finset.range (U n-q+1),
        ((-1 : K)^r * ((U n-q).choose r : K)) •
          split t Z A D E n s (k+r) (k-c) c := by
  let Y := Z+t*A
  have hz : Z^(n-q)=Z^(n-U n)*((-1*t*A)+Y)^(U n-q) := by
    have h : U n ≤ n := min_le_left .. 
    rw [show (-1*t*A)+Y=Z by unfold Y; ring,← pow_add,show n-U n+(U n-q)=n-q by omega]
  unfold slot
  rw [hz, add_pow]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h₄ := Finset.mem_range.mp hr
  unfold split
  rw [Algebra.smul_def,map_mul,map_pow,map_neg,map_one,map_natCast]
  rw [show k+r-(k-c)-c=r by omega, show U n-(k+r)=U n-q-r+(q-k) by omega,
      show t*D+t^2*E=t*(D+t*E) by ring]
  dsimp [Y]
  simp only [pow_add,mul_pow]
  ring

private theorem low_sub {n C s k c : ℕ} (hk : k < 2259) (hc : c < min k (2258-k)+1) :
    low K t Z A D E n C s k c ≤ both K t Z A D E n C s := by
  unfold both
  apply le_sup_of_le_left
  exact (Finset.le_sup (f:=low K t Z A D E n C s k) (Finset.mem_range.mpr hc)).trans
    (Finset.le_sup (f:=fun p => (Finset.range (min p (2258-p)+1)).sup
      (low K t Z A D E n C s p)) (Finset.mem_range.mpr hk))

theorem both_mem (ht : t^9047=0) {n C s q k c : ℕ}
    (hk : k < 2259) (hc : c < min k (2258-k)+1) (hq : bot k n C ≤ q)
    (hQ : q ≤ top k n) :
    slot t Z A D E n (s+k+c) q k c ∈ both K t Z A D E n C s := by
  have hw : q-bot k n C < width k n C := by unfold width; omega
  by_cases hs : width k n C ≤ 6789-s-k
  · apply low_sub K t Z A D E hk hc
    apply Submodule.subset_span
    refine ⟨⟨q-bot k n C,by omega⟩,?_⟩
    simp only [lowCol,hs,ite_true,Nat.add_sub_of_le hq]
  have hkq : k ≤ q := (le_max_left _ _).trans hq
  have hqu : q ≤ U n := by unfold top at hQ; unfold U; omega
  rw [expand_slot K t Z A D E (by omega) hkq hqu]
  apply Submodule.sum_mem
  intro r hr
  apply Submodule.smul_mem
  have hr' := Finset.mem_range.mp hr
  by_cases hl : k+r < 6789-s
  · apply low_sub K t Z A D E hk hc
    apply Submodule.subset_span
    refine ⟨⟨r, by omega⟩, ?_⟩
    simp only [lowCol,hs,ite_false]
  · have hh : k+r ∈ Finset.Icc (6789-s) (U n) := Finset.mem_Icc.mpr (by omega)
    have hi : high K t Z A D E n C s (k+r) ≤ both K t Z A D E n C s :=
      le_sup_of_le_right (Finset.le_sup (f:=high K t Z A D E n C s) hh)
    apply hi
    apply split_mem K t Z A D E ht
    · unfold L; unfold bot at hq; omega
    · omega
    · omega

theorem piece_mem (ht : t^9047=0) {n C i q k c : ℕ}
    (hk : k < 2259) (hc : c < min k (2258-k)+1) (hq : bot k n C ≤ q)
    (hQ : q ≤ top k n) :
    slot t Z A D E n i q k c ∈ piece K t Z A D E n C := by
  by_cases hi : 9047 ≤ i
  · have hz : t^i=0 := by rw [← Nat.add_sub_of_le hi, pow_add,ht,zero_mul]
    simp [slot,hz]
  by_cases hp : i < k+c
  · have hs : pos K t Z A D E n C k c ≤ piece K t Z A D E n C := by
      apply le_sup_of_le_left
      exact (Finset.le_sup (f:=pos K t Z A D E n C k) (Finset.mem_range.mpr hc)).trans
        (Finset.le_sup (f:=fun p => (Finset.range (min p (2258-p)+1)).sup
          (pos K t Z A D E n C p)) (Finset.mem_range.mpr hk))
    apply hs
    apply Submodule.subset_span
    refine ⟨⟨⟨q-bot k n C,by unfold width; omega⟩,⟨i,hp⟩⟩,?_⟩
    simp only [posCol,Nat.add_sub_of_le hq]
  · let s := i-(k+c)
    have hs : s ∈ Finset.range 9047 := Finset.mem_range.mpr (by unfold s; omega)
    have hl : both K t Z A D E n C s ≤ piece K t Z A D E n C :=
      le_sup_of_le_right (Finset.le_sup (f:=both K t Z A D E n C) hs)
    apply hl
    rw [show i=s+k+c by unfold s;omega]
    exact both_mem K t Z A D E ht hk hc hq hQ

end
end Koala6971.TrimBank.Window2421.PoleLift
end Pack

section Pack
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace Koala6971.TrimBank.Window2421
noncomputable section
open scoped BigOperators
open Fees PoleLift
variable {R : Type} [CommRing R]

theorem local_rank (K : Type) [Field K] [Algebra K R]
    (C : ℕ) (hC : C = 10297 ∨ C = 14433)
    (t Z A D E : R) (ht : t^9047 = 0) :
    Module.Finite K (Submodule.span K (localJets C t Z A D E)) ∧
    Module.finrank K (Submodule.span K (localJets C t Z A D E)) ≤ poleFee C := by
  let W := fun n => piece K t Z A D E n C
  have hp := Priced.total (Finset.range (6789+C+1)) W _
    (fun n => piece_price K t Z A D E n C)
  apply (hp.weak (pole_price C hC)).down
  apply Submodule.span_le.mpr
  rintro f ⟨i,l,a,b,c,hl,hq,hj,htop,rfl⟩
  let n := a+b+c+l
  let q := a+b+c
  let k := b+c
  have hn : n ∈ Finset.range (6789+C+1) := Finset.mem_range.mpr (by unfold n; omega)
  apply Finset.le_sup (f:=W) hn
  have low : bot k n C ≤ q := by unfold bot k n q; omega
  have high : q ≤ top k n := by unfold top k n q; omega
  have hi := piece_mem K t Z A D E ht (i:=i) (by unfold k; omega)
    (c:=c) (by unfold k; omega) low high
  unfold slot at hi
  rw [show n-q=l by unfold n q; omega, show q-k=a by unfold k q; omega,
    show k-c=b by unfold k; omega] at hi
  exact hi

#print axioms local_rank
end
end Koala6971.TrimBank.Window2421
end Pack
