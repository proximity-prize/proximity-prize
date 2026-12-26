import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.Arc117
set_option linter.all false

/-! A linear last coordinate allows using the first derivative itself as a
denominator throughout the reconstruction and continuation arguments. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}


theorem simple_fixed (d : Derivation ℤ E E) (R : MvPolynomial Coord E) :
    (Coast.simple R d).differential d R = 0 :=
  Implicit.delta_Q d (after 3) R 3

theorem simple_rate (d : Derivation ℤ E E) (R : MvPolynomial Coord E)
    (hlin : pderiv 3 (pderiv 3 R) = 0) :
    (Coast.simple R d).differential d (Coast.simple R d).D =
      (Coast.simple R d).D * (Coast.simple R d).R := by
  change Implicit.delta d (after 3) R 3 (pderiv 3 R) = _
  rw [Implicit.delta_formula,hlin,mul_zero,sub_zero]
  rfl

theorem simple_next (d : Derivation ℤ E E) (R : MvPolynomial Coord E)
    (i : Coord) (hi : i < 3) :
    (Coast.simple R d).v i = (Coast.simple R d).D * MvPolynomial.X ⟨i.val+1,by omega⟩ := by
  simp only [Coast.simple,Implicit.W,ite_eq_right hi.ne,sub_zero,after,dite_eq_left hi]

theorem Orbit.simple_lower (h : Orbit φ (Coast.simple R d) d δ₀) :
    ∀ i : Coord,φ (MvPolynomial.X i) = δ₀^[i.val] (φ (MvPolynomial.X 0)) := by
  have he (i : Coord) (hi : i < 3) :
      φ (MvPolynomial.X ⟨i.val+1,by omega⟩) = δ₀ (φ (MvPolynomial.X i)) := by
    have hh := h.coeff (MvPolynomial.X i)
    rw [Motion.differential,dr_X,simple_next _ _ i hi,map_mul] at hh
    exact mul_left_cancel₀ h.denom hh
  intro i
  fin_cases i
  · rfl
  · exact he 0 (by decide)
  · exact (he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))
  · exact (he 2 (by decide)).trans (congrArg δ₀
      ((he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))))

section
variable [Algebra k F] [Algebra E H]

theorem OldPoint.simple_orbit (h : OldPoint k φ δ₀ P Q)
    (hf : Fresh k F E H) (he : NaturalDeriv k d) (hd : NaturalDeriv F δ)
    (hR : newPoint E H P Q R = 0) (hs : φ (pderiv 3 R) ≠ 0)
    (hlin : pderiv 3 (pderiv 3 R) = 0) :
    Orbit (newPoint E H P Q).toRingHom (Coast.simple R d) d δ := by
  let g := newPoint E H P Q
  have hp : g (pderiv 3 R) ≠ 0 := fun h' => hs (h.specialize hf h')
  have hD : g (Coast.simple R d).D ≠ 0 := hp
  refine orbit_last ?_ ?_ hR hp (simple_fixed ..) hD (simple_rate _ _ hlin)
  · intro c
    change δ (g (C c)) = g (C (d c))
    have hc (a : E) : g (C a) = algebraMap E H a := g.commutes a
    rw [hc,hc,hf.deriv he hd]
  · intro i hi
    change g ((Coast.simple R d).v i) = g (Coast.simple R d).D*δ (g (MvPolynomial.X i))
    rw [simple_next _ _ i hi,map_mul]
    congr 1
    unfold g
    rw [newPoint_var,newPoint_var,h.old.new_value hd,h.old.new_value hd]
    exact Function.iterate_succ_apply' _ _ _

theorem Reconstruction.simple_old (h : Reconstruction φ b ι (ν Polynomial.X)
    (Coast.simple R d) d n s) (he : NaturalDeriv k d)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hc' : ∀ a,d (ι a) = 0) (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hn : 0 < n) (hs : s ≤ 37236) :
    OldPoint k φ h.deriv h.num h.den := by
  refine ⟨h.physical hc' he.var hf hn hs,hc,?_,h.orbit.simple_lower⟩
  intro c
  have hd : h.deriv (baseMap φ (lifted E c)) =
      baseMap φ (d (lifted E c)) := h.orbit.base _
  rw [←hc,hd,he.constant,map_zero]

end

section
variable [Algebra k F]

theorem Reconstruction.simple_rank
    (g : Reconstruction φ b ι (ν Polynomial.X) (Coast.simple R d) d n r.x)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hW : (Coast.simple R d).Small W s) (hw : ∀ j,j ≠ 0 → 1 ≤ W j) (hs : 0 < s)
    (hlin : pderiv 3 (pderiv 3 R) = 0)
    (hR : R ∈ RingHom.ker φ) (hR' : ShortEq k R)
    (hcut : ChartBound k (RingHom.ker φ)
      ((Coast.simple R d).check d b ι (ν Polynomial.X) n r.x) m)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((51000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  let H := FractionRing (Polynomial F)
  letI := (freshMap k E F H).toAlgebra
  have h : Fresh k F E H := fun p => freshMap_apply p
  obtain ⟨δ,hδ⟩ := natural_exists F H
  let θ := newPoint E H g.num g.den
  have hp : 0 < n := by omega
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,hd.constant]
  have ho := g.simple_old hd hc hι hf hp hr.bounds.2.2.1
  have hker := ho.specialize h
  have hgen : ∀ S ∈ RingHom.ker φ,ShortEq k S → S ∈ RingHom.ker θ.toRingHom :=
    fun _ => ho.extend h hchar
  have hsep : φ (MvPolynomial.pderiv 3 R) ≠ 0 := g.orbit.denom
  have hor := ho.simple_orbit h hd hδ (hgen _ hR hR') hsep hlin
  have hθ : θ (MvPolynomial.X (Coast.simple R d).value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den := by
    change newPoint E H _ _ (MvPolynomial.X 0) = _
    rw [newPoint_var]
    change newJet H g.num g.den 0 = _
    rw [newJet,rawJet,pow_one]
  have hQ : algebraMap (Polynomial F) H g.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h',Polynomial.eval_zero])
  have hg := g.continued h hc hi hd hδ hf hp
    (fun i hi' => hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
  apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))

end

structure SimpleInvariant (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  linear : pderiv 3 (pderiv 3 Q) = 0
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (Coast.simple Q d).Regular d (j z)
  speed₁ : (Coast.simple Q d).Small B.S s
  speed₂ : (Coast.simple Q d).Small B.T v
  tangent : Tangent ((Coast.simple Q d).differential d) P
  singular : (Coast.simple Q d).check d basis ι u n r.x ∈ P

section
variable {P₁ : Ideal (MvPolynomial Coord E)} {Q₁ : MvPolynomial Coord E}
  {basis : f.Basis} {j₁ : K → Coord → E}

theorem SimpleInvariant.reconstruct (h : SimpleInvariant P₁ T basis ι u d j₁ n r B₀ l s v₀ Q₁)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ r.surface) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P₁ = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (Coast.simple Q₁ d) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P₁ h.heavy.prime
  have hD : φ (Coast.simple Q₁ d).D ≠ 0 := h.sep
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [simple_rate _ _ h.linear,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (r.surface:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end

theorem SimpleInvariant.closed (h : SimpleInvariant D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((Coast.simple R d).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (Coast.simple R d) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.simple_lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*v₀*L) := by
    refine g.simple_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) hv h.linear h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    exact (h.regular z hz).unit
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=30000000*v₀*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)*L by positivity])
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Aster71
end
