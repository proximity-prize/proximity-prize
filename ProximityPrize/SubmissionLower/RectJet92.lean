import ProximityPrize.SubmissionLower.Jet88Price

/- Independent seed degrees in the Hilbert estimate. Adapted from gunjoh001
   (8991a39f, Apache-2.0) Jet88Box, Jet88Tight, Jet88Ref, Jet88Clean,
   Jet88Lift. Rectangular count and mixed difference by Codex GPT-6. -/
noncomputable section
namespace Research6969.RectJet92
open Jet88 (Coord Base Word wz joint ewz ejoin)
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

abbrev Side := Fin 2 → ℕ
def scale (s:Side) (N:ℕ) : Side := fun i => s i * N
def wa (i:Fin 2) (x:Coord) := if x=some (some i) then 1 else 0
theorem ewa (m:Coord →₀ ℕ) (i:Fin 2) : m.weight (wa i) = m (some (some i)) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  simp [wa,mul_ite]

private def quad (w y x z:ℕ) : Coord →₀ ℕ :=
  ((Finsupp.equivFunOnFinite.symm ![x,z]).optionElim y).optionElim w

private theorem degree_pair (m:Fin 2 →₀ ℕ) : m.degree=m 0+m 1 := by
  change m.sum (fun _ n=>n)=m 0+m 1
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two]

@[simp] private theorem quad_w (w y x z:ℕ) : quad w y x z none=w := by simp [quad]
@[simp] private theorem quad_y (w y x z:ℕ) : quad w y x z (some none)=y := by simp [quad]
@[simp] private theorem quad_x (w y x z:ℕ) : quad w y x z (some (some 0))=x := by simp [quad]
@[simp] private theorem quad_z (w y x z:ℕ) : quad w y x z (some (some 1))=z := by simp [quad]
private theorem quad_eta (m:Coord →₀ ℕ) :
    quad (m none) (m (some none)) (m (some (some 0))) (m (some (some 1)))=m := by
  ext i
  rcases i with _|(_|i)
  · simp
  · simp
  · fin_cases i <;> simp

def pts (z y:ℕ) (u:Side) : Set (Coord →₀ ℕ) :=
  {m | m none ≤ z ∧ m none + m.some none ≤ y ∧ ∀ i, m (some (some i)) ≤ u i}

def split (z y:ℕ) (u:Side) :
    pts z y u ≃ Σ i : Fin (min z y + 1), Fin (y-i.val+1) × Fin (u 0+1) × Fin (u 1+1) where
  toFun m := ⟨⟨m.1 none, by have := m.2.1; have := m.2.2.1; omega⟩,
    ⟨m.1 (some none),by change m.1 (some none)<y-m.1 none+1;have h:=m.2.2.1;rw [Finsupp.some_apply] at h;omega⟩,
    ⟨m.1 (some (some 0)),Nat.lt_succ_of_le (m.2.2.2 0)⟩,
    ⟨m.1 (some (some 1)),Nat.lt_succ_of_le (m.2.2.2 1)⟩⟩
  invFun p := ⟨quad p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1,by
    rcases p with ⟨⟨w,hw⟩,⟨t,ht⟩,⟨x,hx⟩,⟨v,hv⟩⟩
    change t < y-w+1 at ht
    simp only [pts,Set.mem_ofPred_eq,Finsupp.some_apply,quad_w,quad_y] at *
    refine ⟨by omega,by omega,?_⟩
    intro i
    fin_cases i <;> simp <;> omega⟩
  left_inv m := Subtype.ext (quad_eta m.1)
  right_inv p := by
    rcases p with ⟨⟨w,hw⟩,⟨t,ht⟩,⟨x,hx⟩,⟨v,hv⟩⟩
    have inv (m:Coord →₀ ℕ) (w t x v:ℕ) (e1:m none=w) (e2:m (some none)=t)
        (e3:m (some (some 0))=x) (e4:m (some (some 1))=v)
        (hm:m none<min z y+1) (hn:m (some none)<y-m none+1)
        (ha:m (some (some 0))<u 0+1) (hb:m (some (some 1))<u 1+1)
        (hw:w<min z y+1) (ht:t<y-w+1) (hx:x<u 0+1) (hv:v<u 1+1) :
        (⟨⟨m none,hm⟩,⟨m (some none),hn⟩,⟨m (some (some 0)),ha⟩,⟨m (some (some 1)),hb⟩⟩ :
          Σ i : Fin (min z y + 1), Fin (y-i.val+1) × Fin (u 0+1) × Fin (u 1+1)) =
        ⟨⟨w,hw⟩,⟨t,ht⟩,⟨x,hx⟩,⟨v,hv⟩⟩ := by subst w; subst t; subst x; subst v; rfl
    exact inv (quad w t x v) w t x v (quad_w ..) (quad_y ..) (quad_x ..) (quad_z ..)
      (by rw [quad_w];exact hw) (by rw [quad_w,quad_y];exact ht)
      (by rw [quad_x];exact hx) (by rw [quad_z];exact hv) hw ht hx hv

instance pts_finite (z y:ℕ) (u:Side) : Finite (pts z y u) :=
  Finite.of_equiv _ (split z y u).symm

variable {F : Type*} [Field F]
def box (F : Type*) [Field F] (z y:ℕ) (u:Side) : Submodule F (Word F) :=
  restrictSupport F (pts z y u)
instance box_finite (z y:ℕ) (u:Side) : Module.Finite F (box F z y u) :=
  restrictSupport_finite (Set.toFinite _)
def size (z y:ℕ) (u:Side) :=
  ∑ i ∈ Finset.range (min z y + 1), ((y-i+1) * ((u 0+1)*(u 1+1)))
theorem rk (z y:ℕ) (u:Side) : Module.finrank F (box F z y u) = size z y u := by
  rw [box, Module.finrank_eq_nat_card_basis (basisRestrictSupport F _),
    Nat.card_congr (split z y u), Nat.card_sigma]
  simp only [Nat.card_prod,Nat.card_fin,size]
  exact Fin.sum_univ_eq_sum_range (fun i => (y-i+1) * ((u 0+1)*(u 1+1))) _

theorem mem_box {z y:ℕ} {u:Side} {P:Word F} :
    P ∈ box F z y u ↔ P.weightedTotalDegree wz ≤ z ∧
        P.weightedTotalDegree joint ≤ y ∧ ∀ i, P.weightedTotalDegree (wa i) ≤ u i := by
  change (∀ m ∈ P.support, m none ≤ z ∧ m none + m.some none ≤ y ∧
    ∀ i, m (some (some i)) ≤ u i) ↔ _
  simp only [weightedTotalDegree, Finset.sup_le_iff, ewz, ejoin, ewa]
  exact ⟨fun h => ⟨fun m a => (h m a).1,fun m a => (h m a).2.1,
    fun i m a => (h m a).2.2 i⟩,fun h m a => ⟨h.1 m a,h.2.1 m a,fun i => h.2.2 i m a⟩⟩

theorem box_mul {c a z y:ℕ} {b u:Side} {P Q : Word F}
    (p : P ∈ box F c a b) (q : Q ∈ box F z y u) :
    P*Q ∈ box F (c+z) (a+y) (b+u) := by
  rw [mem_box] at p q ⊢
  exact ⟨(weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add p.1 q.1),
    (weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add p.2.1 q.2.1),
    fun i => (weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add (p.2.2 i) (q.2.2 i))⟩

theorem single_mem {r:ℕ} {s:Side} (hr:0<r) (hs:∀ j,0<s j) (i:Coord) :
    Finsupp.single i 1 ∈ pts 1 r s := by
  have b (j:Fin 2) : Finsupp.single i (1:ℕ) (some (some j)) ≤ s j := by
    rw [Finsupp.single_apply]
    have := hs j
    split <;> omega
  refine ⟨?_,?_,b⟩ <;> rcases i with _|(_|i) <;>
    simp [Finsupp.some_apply,Finsupp.single_apply] <;> omega
def pack (F : Type*) [Field F] (r : ℕ) (s : Side) :
    MvPolynomial (pts 1 r s) F →ₐ[F] Word F :=
  aeval fun m => monomial m.1 1
theorem pack_surj {r : ℕ} {s : Side} (hr : 0 < r) (hs : ∀ i, 0 < s i) :
    Function.Surjective (pack F r s) := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, by simp [pack]⟩
  | add P Q hp hq =>
    obtain ⟨P', rfl⟩ := hp
    obtain ⟨Q', rfl⟩ := hq
    exact ⟨P' + Q', map_add _ _ _⟩
  | mul_X P i hp =>
    obtain ⟨P', rfl⟩ := hp
    have hi := single_mem hr hs i
    exact ⟨P' * MvPolynomial.X ⟨_, hi⟩, by rw [map_mul, pack, aeval_X, MvPolynomial.X]⟩
theorem pack_mem {r N : ℕ} {s : Side} {P : MvPolynomial (pts 1 r s) F} (hP : P.totalDegree ≤ N) :
    pack F r s P ∈ box F N (r*N) (scale s N) := by
  have key (w : Coord → ℕ) (c : ℕ) (hw : ∀ m : pts 1 r s, m.1.weight w ≤ c) :
      (pack F r s P).weightedTotalDegree w ≤ c * N := by
    refine (weightedTotalDegree_aeval_le_of_le (fun _ ↦ c) w _ P fun m ↦ ?_).trans ?_
    · exact (Finset.sup_le fun d hd ↦ by
        rw [Finset.mem_singleton.mp (support_monomial_subset hd)]; exact hw m)
    · refine Finset.sup_le fun d hd ↦ ?_
      have hd' : d.weight (fun _ ↦ c) = c * d.degree := by
        rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Finset.mul_sum]
        simp [mul_comm]
      rw [hd']
      exact Nat.mul_le_mul_left c ((le_totalDegree hd).trans hP)
  rw [mem_box]
  exact ⟨by simpa only [one_mul] using key wz 1 (fun m => by rw [ewz]; exact m.2.1),
    key joint r (fun m => by rw [ejoin]; exact m.2.2.1),
    fun i => key (wa i) (s i) (fun m => by rw [ewa]; exact m.2.2.2 i)⟩


private theorem restore {s u : Side} (h:∀ i,s i≤u i) : s+(u-s)=u := by
  funext i
  exact Nat.add_sub_cancel' (h i)

def cut (G H : Word F) := Ideal.span {G} ⊔ Ideal.span {H}
abbrev chunk (I : Ideal (Word F)) (z y : ℕ) (u:Side) :=
  (box F z y u).map (Ideal.Quotient.mkₐ F I).toLinearMap

theorem hf_le (I : Ideal (Word F)) (r:ℕ) (s:Side) (N g:ℕ) :
    affineHilbertFunction (I.comap (pack F r s)) N ≤
      Module.finrank F (chunk I N (r*N+(r+1+g)) (scale s N)) := by
  let proj := Ideal.quotientMapₐ I (pack F r s) le_rfl
  let L : quotientDegreeLE (I.comap (pack F r s)) N →ₗ[F]
      chunk I N (r*N+(r+1+g)) (scale s N) :=
    (proj.toLinearMap.domRestrict _).codRestrict _ fun x ↦ by
      obtain ⟨p, hp, hpx⟩ := mem_quotientDegreeLE.mp x.2
      rw [LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply, ← hpx]
      obtain ⟨ha,hb,hc⟩ := mem_box.mp (pack_mem hp (r:=r) (s:=s))
      exact ⟨_, mem_box.mpr ⟨ha, hb.trans (Nat.le_add_right _ _), hc⟩, rfl⟩
  exact LinearMap.finrank_le_finrank_of_injective (f := L) fun x y hxy ↦
    Subtype.ext (Ideal.quotientMap_injective (congrArg Subtype.val hxy))

theorem tight {G H : Word F} {r g z y : ℕ} {s v u : Side} (p : Prime G) (nh : ¬ G ∣ H)
    (bG : G ∈ box F 1 (r+1) s) (h0 : H.weightedTotalDegree wz = 0)
    (hg : H.weightedTotalDegree joint = g) (hv : ∀ i, H.weightedTotalDegree (wa i) = v i)
    (zn : 1 ≤ z) (yn : r+1+g ≤ y) (un : ∀ i,s i+v i ≤ u i) :
    Module.finrank F (chunk (cut G H) z y u) + size (z-1) (y-(r+1)) (u-s) +
      size z (y-g) (u-v) ≤ size z y u + size (z-1) (y-(r+1)-g) (u-s-v) := by
  have hn : H ≠ 0 := fun e => nh (by rw [e]; exact dvd_zero _)
  let A := box F (z-1) (y-(r+1)) (u-s)
  let B := box F z (y-g) (u-v)
  let C := box F (z-1) (y-(r+1)-g) (u-s-v)
  let W := box F z y u
  let π := (Ideal.Quotient.mkₐ F (cut G H)).toLinearMap.domRestrict W
  let f := (LinearMap.mulLeft F G).domRestrict A
  let h := (LinearMap.mulLeft F H).domRestrict B
  let m := (LinearMap.mulLeft F (G * H)).domRestrict C
  have fb : Function.Injective f := fun x y h => Subtype.ext (mul_left_cancel₀ p.ne_zero h)
  have hb : Function.Injective h := fun x y h => Subtype.ext (mul_left_cancel₀ hn h)
  have v1 : f.range ⊔ h.range ≤ π.ker.map W.subtype := by
    refine sup_le ?_ ?_
    · rintro _ ⟨q, rfl⟩
      have mG : G * (q : Word F) ∈ W := by
        have e := box_mul bG q.2
        rw [Nat.add_sub_cancel' zn, Nat.add_sub_cancel' (by omega : r+1≤y),
          restore (s:=s) (u:=u) (fun i => (Nat.le_add_right _ _).trans (un i))] at e
        exact e
      refine ⟨⟨G * q.val, mG⟩, ?_, rfl⟩
      apply LinearMap.mem_ker.mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_left : Ideal.span {G} ≤ cut G H) (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
    · rintro _ ⟨q, rfl⟩
      have mH : H * (q : Word F) ∈ W := by
        have bH : H ∈ box F 0 g v := mem_box.mpr ⟨h0.le,hg.le,fun i => (hv i).le⟩
        have e := box_mul bH q.2
        rw [zero_add, Nat.add_sub_cancel' (by omega : g≤y),
          restore (s:=v) (u:=u) (fun i => (Nat.le_add_left _ _).trans (un i))] at e
        exact e
      refine ⟨⟨H * q.val, mH⟩, ?_, rfl⟩
      apply LinearMap.mem_ker.mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_right : Ideal.span {H} ≤ cut G H) (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
  have v2 : f.range ⊓ h.range ≤ m.range := by
    rintro _ ⟨⟨a,rfl⟩,⟨b,e⟩⟩
    change H * b.val = G * a.val at e
    obtain ⟨c, hc⟩ := (p.dvd_or_dvd (show G ∣ H * b.val from ⟨a.val,e⟩)).resolve_left nh
    have qa : a.val = H * c := by
      apply mul_left_cancel₀ p.ne_zero
      rw [← e,hc]; ring
    have inC : c ∈ C := by
      by_cases cz : c = 0
      · rw [cz]; exact C.zero_mem
      have b := mem_box.mp (show a.val ∈ box F (z-1) (y-(r+1)) (u-s) from a.2)
      rw [qa, weightedTotalDegree_mul wz H c hn cz, weightedTotalDegree_mul joint H c hn cz, h0, hg] at b
      refine mem_box.mpr ⟨by omega,by omega,?_⟩
      intro i
      have bi:=b.2.2 i
      rw [weightedTotalDegree_mul (wa i) H c hn cz,hv i] at bi
      change v i + _ ≤ u i - s i at bi
      change _ ≤ u i - s i - v i
      omega
    refine ⟨⟨c,inC⟩, ?_⟩
    change G * H * c = G * a.val
    rw [qa,mul_assoc]
  have v3 := (Submodule.finrank_mono v1).trans (Submodule.finrank_map_le _ _)
  have v4 := (Submodule.finrank_mono v2).trans m.finrank_range_le
  have v5 := Submodule.finrank_sup_add_finrank_inf_eq f.range h.range
  rw [LinearMap.finrank_range_of_inj fb, LinearMap.finrank_range_of_inj hb] at v5
  have v6 : Module.finrank F (chunk (cut G H) z y u) + Module.finrank F π.ker = Module.finrank F W := by
    have e := π.finrank_range_add_finrank_ker
    unfold π at e
    rw [LinearMap.range_domRestrict] at e
    exact e
  unfold A B at v5
  unfold C at v4
  simp only [rk] at v4 v5
  change _ = Module.finrank F (box F z y u) at v6
  rw [rk] at v6
  omega

open Filter
def rate (r:ℕ) (s:Side) (g:ℕ) (v:Side) :=
  6*g*(s 0)*(s 1)+(6*r-1)*(s 0*v 1+s 1*v 0)

def ref (r:ℕ) (s:Side) (g:ℕ) (v:Side) : Polynomial ℚ :=
  let a := (s 0:ℚ)*s 1
  let b := (s 0:ℚ)+s 1
  let c := (v 0:ℚ)+v 1-(v 0:ℚ)*v 1
  let e := (s 0:ℚ)*v 1+(s 1:ℚ)*v 0
  let h := 2*((r:ℚ)+2+g)
  Polynomial.C ((6*g*a+(6*r-1:ℚ)*e)/2) * Polynomial.X^2 +
    Polynomial.C ((4*r*c+(h+3+2*g)*e+2*g*(2*b-2*e-a))/2) * Polynomial.X +
    Polynomial.C ((h*c+2*g*(1-c))/2)
theorem bound_ref (r:ℕ) (s:Side) (g:ℕ) (v:Side) : (ref r s g v).natDegree ≤ 2 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · apply Polynomial.natDegree_add_le_of_degree_le
    · exact Polynomial.natDegree_C_mul_X_pow_le _ _
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · simp
theorem value_ref (r:ℕ) (s:Side) (g:ℕ) (v:Side) (hr : 0 < r) :
    (Nat.factorial 2 : ℚ) * (ref r s g v).coeff 2 = rate r s g v := by
  simp only [ref, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C, rate, show Nat.factorial 2=2 from rfl]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ 6*r)]
  norm_num
  ring

theorem size_cast (z y : ℕ) (u:Side) (zy : z ≤ y) : (size z y u : ℚ) =
    (z+1:ℚ)*(2*(y+1)-z)*(u 0+1)*(u 1+1)/2 := by
  have bound : ∀ i ∈ Finset.range (z+1), i ≤ y := fun i hi => by
    have := Finset.mem_range.mp hi
    omega
  have sm : 2 * (∑ i ∈ Finset.range (z+1), ((y-i+1 : ℕ):ℚ)) =
      (z+1:ℚ)*(2*(y+1)-z) := by
    have sum_i : (∑ i ∈ Finset.range (z+1), (i : ℚ)) * 2 = (z+1:ℚ) * z := by
      rw [← Nat.cast_sum]
      exact_mod_cast (show (∑ i ∈ Finset.range (z+1), i) * 2 = (z+1) * z from by
        simpa only [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (z+1))
    have conv (i) (hi : i ∈ Finset.range (z+1)) :
        ((y-i+1 : ℕ):ℚ) = (y+1:ℚ)-i := by
      rw [Nat.cast_add,Nat.cast_sub (bound i hi),Nat.cast_one]; ring
    rw [Finset.sum_congr rfl conv,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    linarith
  unfold size
  rw [min_eq_left zy,← Finset.sum_mul,Nat.cast_mul,Nat.cast_sum]
  change (∑ i ∈ Finset.range (z+1), ((y-i+1:ℕ):ℚ)) * _ = _
  push_cast at sm ⊢
  linear_combination ((u 0+1:ℚ)*(u 1+1)/2) * sm

theorem eval_ref (r:ℕ) (s:Side) (g:ℕ) (v:Side) (N:ℕ) (np : 1 ≤ N)
    (yn : N ≤ r*N) (un : ∀ i, s i+v i ≤ scale s N i) :
   (ref r s g v).eval (N : ℚ) =
    (size N ((r*N+(r+1+g))) (scale s N):ℚ) + size (N-1) ((r*N+(r+1+g))-(r+1)-g) (scale s N-s-v) -
      size (N-1) ((r*N+(r+1+g))-(r+1)) (scale s N-s) - size N ((r*N+(r+1+g))-g) (scale s N-v) := by
  simp only [ref,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
     Polynomial.eval_X]
  rw [size_cast _ _ _ (by omega), size_cast _ _ _ (by omega),
    size_cast _ _ _ (by omega), size_cast _ _ _ (by omega)]
  simp only [Pi.sub_apply,scale] at *
  have h := un 0
  have k := un 1
  rw [Nat.cast_sub np, Nat.cast_sub (by omega : g ≤ (r*N+(r+1+g))-(r+1)),
    Nat.cast_sub (by omega : v 0≤s 0*N-s 0),Nat.cast_sub (by omega : v 1≤s 1*N-s 1),
    Nat.cast_sub (by omega : r+1≤(r*N+(r+1+g))), Nat.cast_sub (by omega : s 0≤s 0*N),
    Nat.cast_sub (by omega : s 1≤s 1*N),
    Nat.cast_sub (by omega : g≤(r*N+(r+1+g))), Nat.cast_sub (by omega : v 0≤s 0*N),
    Nat.cast_sub (by omega : v 1≤s 1*N)]
  push_cast
  ring

variable {G H : Word F} {r g : ℕ} {s v:Side}
theorem incidence (p : Prime G) (nh : ¬ G ∣ H)
    (bG : G ∈ box F 1 (r+1) s) (h0 : H.weightedTotalDegree wz = 0)
    (hg : H.weightedTotalDegree joint = g) (hv : ∀ i,H.weightedTotalDegree (wa i) = v i)
    (hr : 0 < r) (hs : ∀ i,0 < s i)
    (dim : (affineHilbertPolynomial ((cut G H).comap (pack F r s))).natDegree = 2) :
    affineDegree ((cut G H).comap (pack F r s)) ≤ (rate r s g v : ℚ) := by
  refine (affineDegree_le_of_eventually_affineHilbertFunction_le dim
    (bound_ref r s g v) ?_).trans_eq (value_ref r s g v hr)
  filter_upwards [eventually_ge_atTop (r+s 0+s 1+g+v 0+v 1+1)] with N hN
  have yn : N ≤ r*N := Nat.le_mul_of_pos_left N hr
  have un : ∀ i, s i+v i ≤ scale s N i := by
    intro i
    exact (by fin_cases i <;> simp <;> omega : s i+v i≤N).trans (Nat.le_mul_of_pos_left N (hs i))
  rw [eval_ref _ _ _ _ _ (by omega) yn un, le_sub_iff_add_le, le_sub_iff_add_le]
  have v1 := tight p nh bG h0 hg hv (by omega : 1≤N) (show r+1+g ≤ (r*N+(r+1+g)) by omega) un
  have v2 := hf_le (cut G H) r s N g
  exact_mod_cast (by omega : affineHilbertFunction ((cut G H).comap (pack F r s)) N +
      size N ((r*N+(r+1+g))-g) (scale s N-v) + size (N-1) ((r*N+(r+1+g))-(r+1)) (scale s N-s) ≤
      size N ((r*N+(r+1+g))) (scale s N) + size (N-1) ((r*N+(r+1+g))-(r+1)-g) (scale s N-s-v))

theorem lift_cut (hr : 0 < r) (hs : ∀ i,0 < s i) {h : MvPolynomial (pts 1 r s) F} :
    (cut G (pack F r s h)).comap (pack F r s) =
      (Ideal.span {G}).comap (pack F r s) ⊔ Ideal.span {h} := by
  let f := pack F r s
  have hf : Function.Surjective f := pack_surj hr hs
  let P := (Ideal.span {G}).comap f ⊔ Ideal.span {h}
  have eq : Ideal.map f P = cut G (f h) := by
    rw [show P = _ from rfl, Ideal.map_sup, Ideal.map_comap_of_surjective f hf,
      Ideal.map_span,Set.image_singleton]
    rfl
  change (cut G (f h)).comap f = P
  rw [← eq,Ideal.comap_map_of_surjective f hf]
  exact sup_eq_left.mpr ((Ideal.comap_mono (f:=f) bot_le).trans le_sup_left)

theorem clean (p : Prime G) (nh : ¬ G ∣ H) (hr : 0 < r) (hs : ∀ i,0 < s i)
    (Q : Ideal (MvPolynomial (pts 1 r s) F))
    (hQ : Q ∈ ((cut G H).comap (pack F r s)).minimalPrimesFinset) :
    (affineHilbertPolynomial Q).natDegree = 2 ∧
    (affineHilbertPolynomial ((cut G H).comap (pack F r s))).natDegree = 2 := by
  obtain ⟨h,rfl⟩ := pack_surj hr hs H
  have q := Ideal.mem_minimalPrimesFinset.mp hQ
  rw [lift_cut hr hs] at q ⊢
  let P := (Ideal.span {G}).comap (pack F r s)
  have gp := (Ideal.span_singleton_prime p.ne_zero).mpr p
  have dim : (affineHilbertPolynomial P).natDegree = 3 := by
    have d := natDegree_affineHilbertPolynomial_span_singleton_add_one p.ne_zero gp.ne_top
    have v : Nat.card Coord = 4 := by simp [Coord,Base,Nat.card_eq_fintype_card]
    unfold P
    rw [natDegree_affineHilbertPolynomial_comap_of_surjective _ (pack_surj hr hs)]
    omega
  have pin : P.IsPrime := Ideal.comap_isPrime _ _
  have hm : h ∉ P := fun e => nh (Ideal.mem_span_singleton.mp e)
  have d1 := principalCut_natDegree_affineHilbertPolynomial_add_one hm q
  have reg : IsLeftRegular (Ideal.Quotient.mk P h) :=
    fun x y hxy => mul_left_cancel₀ (fun e => hm (Ideal.Quotient.eq_zero_iff_mem.mp e)) hxy
  have d2 := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le reg le_rfl).1
  have d3 := natDegree_affineHilbertPolynomial_le_of_le q.le
  change (affineHilbertPolynomial Q).natDegree = 2 ∧
    (affineHilbertPolynomial (P ⊔ Ideal.span {h})).natDegree = 2
  unfold P at *
  omega

theorem charges (p : Prime G) (nh : ¬ G ∣ H) (hr : 0 < r) (hs : ∀ i,0 < s i)
    (bG : G ∈ box F 1 (r+1) s) (bH : H ∈ box F 0 g v) :
    (∑ Q ∈ ((cut G H).comap (pack F r s)).minimalPrimesFinset, affineDegree Q) ≤
      (rate r s g v : ℚ) := by
  rcases ((cut G H).comap (pack F r s)).minimalPrimesFinset.eq_empty_or_nonempty with e|⟨q,hq⟩
  · rw [e,Finset.sum_empty]; exact Nat.cast_nonneg _
  have hv := (clean p nh hr hs q hq).2
  refine (sum_affineDegree_minimalPrimes_le fun Q hQ => (clean p nh hr hs Q hQ).1.trans hv.symm).trans ?_
  obtain ⟨h0,h1,h2⟩ := mem_box.mp bH
  refine (incidence p nh bG (Nat.eq_zero_of_le_zero h0) (v:=fun i => H.weightedTotalDegree (wa i)) rfl (fun i => rfl) hr hs hv).trans ?_
  rw [Nat.cast_le]
  unfold rate
  have ha := h2 0
  have hb := h2 1
  gcongr

#print axioms charges
end Research6969.RectJet92
