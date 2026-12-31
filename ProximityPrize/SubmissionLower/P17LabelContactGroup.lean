import ProximityPrize.SubmissionLower.P16BevelTangent

section PartP16LabelContact
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {α : k} {D Y₀ : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

def shelter (ρ : K →+* k) (fam : Family) (D : Polynomial k) (S : Axis k)
    (m a w l n : ℕ) :=
  Banner.palette l (vault (grid ρ) (word ρ fam) m a w w (131071+D.natDegree) n) ⊓
    (atPole D a).comap (S.swap l)

theorem shelter_pole (hp : P∈shelter ρ fam D S m a w l n)
    (hr : S.residue D α Y₀) (hc : IsCoprime D S.determinant)
    (Z₀ : Polynomial k) (hd : D ∣ Z₀) (i : ℕ) :
    cc D^(a-i) ∣ aeval (perturb Y₀ Z₀) (atLabel α i P) := by
  let φ := (aeval (R:=Polynomial k) (perturb Y₀ Z₀)).toRingHom
  have ht : φ (cc D) ∣ φ (xx 0)-φ (cc Y₀) := by
    change aeval (perturb Y₀ Z₀) (cc D) ∣ aeval (perturb Y₀ Z₀) (xx 0)-aeval (perturb Y₀ Z₀) (cc Y₀)
    rw [aeval_X,aeval_C,aeval_C,algebraMap_eq,perturb,Pi.add_apply,arc_eq]
    change cc D ∣ cc Y₀ + xx 0 * cc Z₀ - cc Y₀
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (map_dvd cc hd) _
  have hx : P ∈ rack k l a w := palette_mono le_rfl (inf_le_left.trans phys_le) hp.1
  have hh : S.swap l P - Polynomial.C (0:Form k) * (0 : Labels k) ∈ atPole D a := by
    rw [mul_zero,sub_zero (S.swap l P)]
    exact hp.2
  obtain ⟨U,hU⟩ := Axis.pull (φ:=φ) hr ht hx (by simp : (0 : Labels k).natDegree ≤ l) hh i
  rw [zero_mul,sub_zero] at hU
  change aeval (perturb Y₀ Z₀) (cc D)^(a-i) ∣
    aeval (perturb Y₀ Z₀) (cc (S.determinant^l)*atLabel α i P) at hU
  rw [map_mul,aeval_C,aeval_C,algebraMap_eq,map_pow] at hU
  exact (hc.map cc).pow_left.pow_right.dvd_of_dvd_mul_left hU

variable [CharP k 2130706433]

theorem shelter_order (τ : Swell.Trace ρ fam D S) (hp : P∈shelter ρ fam D S m a w l n)
    (hdeg : n+r≤m*178305+D.natDegree*a)
    (hz : z∈fam.labels) (hij : 1069*i+47234*j≤r) :
    toE (atLabel (ρ z) i P) ∈ thick (jets z) (j+1) := by
  obtain ⟨J,hJ,hc⟩ := fam.choose_hits hz
  let Y₀ := (fam.g z).map ρ
  let B := locator (grid ρ) J
  let Z₀ := D*B
  have hn := τ.nonzero
  have hb : B≠0 := locator_ne _ _
  have hZ : Z₀≠0 := mul_ne_zero hn hb
  have hw : B.natDegree=178305 := (locator_degree ..).trans hc
  have hh := τ.short
  have hY : Y₀.natDegree≤(131071+D.natDegree) := (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
  have hd : Z₀.natDegree ≤ (131071+D.natDegree)+47234 := by
    rw [show Z₀=D*B from rfl,Polynomial.natDegree_mul hn hb,hw]
    omega
  have hv := label_mem hp.1 (ρ z) i
  obtain ⟨hs,ha⟩ := mem_vault.mp hv
  by_cases hn' : 0<n
  · have hs' := ((physical_iff hn').mp hs).2
    refine order_of_perturb hZ fun x hx => ?_
    let F := aeval (perturb Y₀ Z₀) (atLabel (ρ z) i P)
    have h₁ : D^(a-i) ∣ F.coeff x := by
      have hh := shelter_pole hp (τ.residue z hz) τ.clean Z₀ (dvd_mul_right ..) i
      rw [←map_pow,C_dvd_iff_dvd_coeff] at hh
      exact hh x
    have h₂ : B^m ∣ F.coeff x := by
      apply packet_dvd (grid_inj ρ)
      intro v hi
      have hY' : Y₀.eval (grid ρ v) = word ρ fam v := by
        rw [show Y₀=(fam.g z).map ρ from rfl,grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hJ hi)]
        rfl
      have hb' : B.eval (grid ρ v)=0 := (locator_eval _ _ (grid_inj ρ) v).mpr hi
      exact perturb_pass hY' (by rw [show Z₀=D*B from rfl,Polynomial.eval_mul,hb',mul_zero]) (ha v)
    have hcop : IsCoprime D B := IsCoprime.prod_right (fun v _ => τ.sites v)
    by_contra he
    have h₃ := Polynomial.natDegree_le_of_dvd (hcop.pow_left.pow_right.mul_dvd h₁ h₂) he
    rw [Polynomial.natDegree_mul (pow_ne_zero _ hn) (pow_ne_zero _ hb),
      Polynomial.natDegree_pow,Polynomial.natDegree_pow,hw] at h₃
    have h₄ := perturb_total hY hd (le_refl (altitude (131071+D.natDegree) (atLabel (ρ z) i P))) x
    have hi : D.natDegree*a≤(a-i)*D.natDegree+1069*i := by
      rw [mul_comm (a-i)]
      calc
        _ ≤ D.natDegree*(a-i+i) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _
    change (F.coeff x).natDegree ≤ _ at h₄
    omega
  rw [Nat.eq_zero_of_not_pos hn',vault_zero,Submodule.mem_bot] at hv
  rw [hv,map_zero]
  exact zero_mem _

end Pine71.Port
end
end PartP16LabelContact

section PartP16LabelSpace
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

instance finite_shelter : Module.Finite k (shelter ρ fam D S m a w l n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k)
    (show shelter ρ fam D S m a w l n ≤
      Banner.palette l (vault (grid ρ) (word ρ fam) m a w w (131071+D.natDegree) n) from inf_le_left)

theorem shelter_rank (τ : Swell.Trace ρ fam D S) (m a w l n : ℕ) :
    (l+1)*columns a w w (131071+D.natDegree) n ≤ (l+1)*(262144*Contact.cost a w w m) +
      finrank k (poleImage D l a w a) + finrank k (shelter ρ fam D S m a w l n) := by
  let V := vault (grid ρ) (word ρ fam) m a w w (131071+D.natDegree) n
  let U := Banner.palette l V
  have ht := Nat.mul_le_mul_left (l+1) (vault_bound (grid ρ) (word ρ fam) m a w w (131071+D.natDegree) n)
  rw [IRSProfile.card_index,mul_add,←palette_dim] at ht
  refine ht.trans ?_
  rw [add_assoc]
  apply Nat.add_le_add_left
  rw [←image_kernel U ((atPole D a).comap (S.swap l)),←shift_rank U (atPole D a) _
    (S.swap l) (fun x => Iff.rfl)]
  haveI := pole_finite τ.positive l a w a
  apply Nat.add_le_add_right
  apply Submodule.finrank_mono
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨_,S.stable P (palette_mono le_rfl (inf_le_left.trans phys_le) hP),rfl⟩

abbrev JetRing (E : Type) [Field E] := MvPolynomial Coord E
abbrev Scroll (E : Type) [Field E] := Polynomial (JetRing E)

def extend (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E] :
    Labels k →+* Scroll E := Polynomial.mapRingHom (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E))

theorem extend_constant (A : Polynomial k) :
    extend k E (Polynomial.C (cc A))=algebraMap E (Scroll E) (ν A) := by
  change (Polynomial.C (cc A)).map toE=_
  rw [Polynomial.map_C,MvPolynomial.map_C]
  rfl

theorem extend_faithful : faithful (0 : Form k) E (extend k E) := by
  intro t p A h
  rw [map_zero,zero_dvd_iff]
  apply (Polynomial.map_injective toE (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E)))
  change extend k E _ = extend k E 0
  rw [map_zero,map_sum]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  rw [map_mul,extend_constant,Algebra.smul_def]

theorem reduce_height (hP : P ∈ retain (0:Form k) l a w d n r) (j : ℕ)
    (x : Shape) (hx : x ∈ (P.coeff j).support) :
    ((P.coeff j).coeff x).natDegree+d*x.degree+r<n := by
  obtain ⟨A,hA,h⟩ := hP
  obtain ⟨U,hU,he⟩ := in_ceiling.mp h
  rw [map_zero,zero_dvd_iff,sub_eq_zero] at he
  rw [←he] at hU
  have h₀ := (mem_palette.mp hU).2 j
  rw [Polynomial.coeff_C_mul] at h₀
  have hn := MvPolynomial.mem_support_iff.mp hx
  have hx' : x ∈ (cc A*P.coeff j).support := by
    rw [MvPolynomial.mem_support_iff,coeff_C_mul]
    exact mul_ne_zero hA hn
  have ht := (phys_mem.mp h₀ x hx').2
  rw [coeff_C_mul,Polynomial.natDegree_mul hA hn] at ht
  omega

theorem shelter_lower (hP : P∈layer (shelter ρ fam D S m a w l n) 0 l a w (131071+D.natDegree) n r) :
    P∈shelter ρ fam D S m a w l (n-r) := by
  obtain ⟨hd,hv⟩ := mem_palette.mp hP.1.1
  refine ⟨mem_palette.mpr ⟨hd,fun j => ⟨phys_mem.mpr fun x hx => ?_,(hv j).2⟩⟩,hP.1.2⟩
  have he := reduce_height hP.2 j x hx
  exact ⟨(phys_mem.mp (hv j).1 x hx).1,by omega⟩

theorem shelter_stop (hP : P∈layer (shelter ρ fam D S m a w l n) 0 l a w (131071+D.natDegree) n n) : P=0 := by
  have h := (mem_palette.mp (shelter_lower hP).1).2
  rw [Nat.sub_self,vault_zero] at h
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_zero]
  exact h j

end Pine71.Port
end
end PartP16LabelSpace

section PartP16LabelStream
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

variable {ξ : K→+*E} {J : K→Coord→E}
  {T : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}

def Tracks (ξ : K→+*E) (J : K→Coord→E) (T : Finset K) (r : ℕ) (p : Scroll E) :=
  ∀ z∈T,∀ i j : ℕ,1069*i+47234*j≤r →
    (Polynomial.taylor (C (σ:=Coord) (ξ z)) p).coeff i ∈ thick (J z) (j+1)

theorem Tracks.divide {L : JetRing E} (hp : Tracks ξ J T (r+47234*m) (Polynomial.C L * p₀))
    (hL : ∀z∈T,Exact (J z) L m) : Tracks ξ J T r p₀ := by
  intro z hz i j hij
  have he := hp z hz i (j+m) (by omega)
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul] at he
  simpa only [show j+m+1-m=j+1 by omega] using (hL z hz).divide he

def course (ξ : K→+*E) (J : K→Coord→E) (T : Finset K) (a w l r : ℕ)
    (U : Submodule E (Scroll E)) :=
  U ≤ Banner.palette l (flat.frame E a w) ∧ ∀ p∈U,Tracks ξ J T r p

def MaxCost (ξ : K→+*E) (J : K→Coord→E) (T : Finset K) (a w l c : ℕ) :=
  ∀ (n : ℕ) (V : ℕ→Submodule E (Scroll E)), (∀ r<n,course ξ J T a w l r (V r)) →
    ∑ r∈range n,finrank E (V r) ≤ c

def stream (E : Type) [Field E] [Algebra (Polynomial k) E]
    (ρ : K →+* k) (fam : Family) (D : Polynomial k) (S : Axis k)
    (m a w l n r : ℕ) :=
  fleet E (extend k E) (layer (shelter ρ fam D S m a w l n) 0 l a w (131071+D.natDegree) n r)

variable [CharP k 2130706433]

theorem stream_works (τ : Swell.Trace ρ fam D S) (m a w l n r : ℕ)
    (hn : n=m*178305+D.natDegree*a) (hr : r<n) :
    course ((lifted E).comp ρ) jets fam.labels a w l r (stream E ρ fam D S m a w l n r) := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    have ⟨hd,hv⟩ := mem_palette.mp hp.1.1
    exact mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,
      fun i => by rw [show (extend k E p).coeff i = toE (p.coeff i) by
                         exact Polynomial.coeff_map (p:=p) toE i]
                  exact vault_cap (hv i)⟩
  intro p hp z hz i j hij
  let L : Scroll E →ₗ[E] JetRing E :=
    ((Polynomial.lcoeff (JetRing E) i).comp (Polynomial.taylor (C (σ:=Coord) (lifted E (ρ z))))).restrictScalars E
  let W := ((thick (jets z) (j+1)).restrictScalars E).comap L
  have hsub : stream E ρ fam D S m a w l n r ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨P,hP,rfl⟩
    have he := shelter_order (E:=E) τ (shelter_lower hP) (by omega) hz hij
    change (Polynomial.taylor (C (lifted E (ρ z))) (P.map toE)).coeff i ∈ thick (jets z) (j+1)
    rw [label_eq,← Polynomial.coeff_map,Polynomial.map_taylor,MvPolynomial.map_C] at he
    exact he
  exact hsub hp

theorem charge (τ : Swell.Trace ρ fam D S)
    (hn : n=m*178305+D.natDegree*a)
    (hv : MaxCost ((lifted E).comp ρ) jets fam.labels a w l c) :
    finrank k (shelter ρ fam D S m a w l n) ≤ c := by
  let V := shelter ρ fam D S m a w l n
  let U := stream E ρ fam D S m a w l n
  have hc := stream_works (E:=E) τ m a w l n
  have hbill := layer_bill (l:=l) (a:=a) (w:=w) (d:=(131071+D.natDegree)) (n:=n)
    (V:=V) (bill:=fun r => finrank E (U r)) (m:=n) (extend_faithful (E:=E)) (by
      intro r hr t p hp hi
      have hf : Module.Finite E (U r) := Submodule.finiteDimensional_of_le (hc r hn hr).1
      have hx : Submodule.span E (Set.range fun i => extend k E (p i)) ≤ U r := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact enters (hp i)
      have ht := Submodule.finrank_mono hx
      rw [finrank_span_eq_card hi,Fintype.card_fin] at ht
      exact ht)
  have he : layer V 0 l a w (131071+D.natDegree) n n = ⊥ :=
    eq_bot_iff.mpr fun _ h => shelter_stop h
  have hz : V≤physically k l a w (131071+D.natDegree) n := fun _ h =>
    palette_mono le_rfl inf_le_left h.1
  rw [layer_start hz,he,finrank_bot,Nat.add_zero] at hbill
  exact hbill.trans (hv n U (fun r hr => hc r hn hr))

end Pine71.Port
end
end PartP16LabelStream

section PartP16LabelPeel
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}

def peel (L : JetRing E) (U : Submodule E (Scroll E)) :=
  U.comap (LinearMap.mulLeft E (Polynomial.C L))

theorem peel_mem : p₀ ∈ peel L U ↔ Polynomial.C L * p₀ ∈ U := Iff.rfl

theorem peel_mul (L₁ L₂ : JetRing E) (U : Submodule E (Scroll E)) :
    peel L₂ (peel L₁ U) = peel (L₁*L₂) U := by
  ext p
  rw [peel_mem,peel_mem,peel_mem,map_mul,mul_assoc]

theorem shrink (hp : p₀ ∈ peel L U) (hne : p₀ ≠ 0)
    (hu : U ≤ Banner.palette l (flat.frame E a w)) (hL : L≠0) :
    L.totalDegree≤a ∧ idx L≤w ∧
      p₀∈Banner.palette l (flat.frame E (a-L.totalDegree) (w-idx L)) := by
  have ⟨hl,hh⟩ := mem_palette.mp (hu (peel_mem.mp hp))
  rw [Polynomial.natDegree_C_mul hL] at hl
  have h (i : ℕ) (hi : p₀.coeff i≠0) :
      L.totalDegree≤a ∧ idx L≤w ∧
      p₀.coeff i∈flat.frame E (a-L.totalDegree) (w-idx L) := by
    have hc := flat_mem.mp (hh i)
    rw [Polynomial.coeff_C_mul,totalDegree_mul_of_isDomain hL hi,idx,weight_mul _ hL hi] at hc
    rw [flat_mem]
    unfold idx
    omega
  have ex : ∃ i,p₀.coeff i ≠ 0 := by
    by_contra! hz
    exact hne (Polynomial.ext fun i => (hz i).trans (Polynomial.coeff_zero i).symm)
  obtain ⟨i,hi⟩ := ex
  refine ⟨(h i hi).1,(h i hi).2.1,mem_palette.mpr ⟨hl,fun j => ?_⟩⟩
  by_cases hj : p₀.coeff j=0
  · rw [hj];exact Submodule.zero_mem _
  exact (h j hj).2.2

theorem smaller (hu : U ≤ Banner.palette l (flat.frame E a w)) (hL : L≠0) :
    peel L U ≤ Banner.palette l (flat.frame E (a-L.totalDegree) (w-idx L)) := by
  intro p hp
  by_cases hn : p=0
  · rw [hn];exact Submodule.zero_mem _
  exact (shrink hp hn hu hL).2.2

theorem peel_course (hu : course ξ J T a w l (r+47234*m) U)
    (hL : L≠0) (ht : T₁⊆T) (hh : ∀z∈T₁,Exact (J z) L m) :
    course ξ J T₁ (a-L.totalDegree) (w-idx L) l r (peel L U) := by
  refine ⟨smaller hu.1 hL,fun p hp => Tracks.divide ?_ hh⟩
  exact fun z hz => hu.2 _ (peel_mem.mp hp) z (ht hz)

def Toll (ξ : K→+*E) (J : K→Coord→E) (T : Finset K) (L : JetRing E) (a w l c : ℕ) :=
  ∀ (n : ℕ) (V : ℕ→Submodule E (Scroll E)), (∀ r<n,course ξ J T a w l r (V r)) →
    ∑ r∈range n,finrank E (V r) ≤ c + ∑ r∈range n,finrank E (peel L (V r))

theorem Toll.combine (p : Toll ξ J T₁ L₁ a w l c)
    (q : Toll ξ J T₂ L₂ (a-L₁.totalDegree) (w-idx L₁) l d)
    (hne : L₁≠0) (h₁ : T₁⊆T) (h₂ : T₂⊆T) (hv : ∀z∈T₂,eval (J z) L₁≠0) :
    Toll ξ J T (L₁*L₂) a w l (c+d) := by
  intro n V h
  have hV : ∀ r<n,course ξ J T₁ a w l r (V r) :=
    fun r hr => ⟨(h r hr).1,fun p hp z hz => (h r hr).2 p hp z (h₁ hz)⟩
  have hW : ∀ r<n,course ξ J T₂ (a-L₁.totalDegree) (w-idx L₁) l r (peel L₁ (V r)) := by
    intro r hr
    exact peel_course (m:=0) (h r hr) hne h₂ fun z hz => Exact.absent (hv _ hz)
  have he := q n (fun r => peel L₁ (V r)) hW
  rw [Nat.add_assoc]
  refine (p n _ hV).trans (Nat.add_le_add_left (he.trans_eq ?_) _)
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [peel_mul]

theorem Toll.finish (p : Toll ξ J T L a w l c) (hL : L≠0)
    (hh : ∀z∈T,Exact (J z) L 1)
    (hp : MaxCost ξ J T (a-L.totalDegree) (w-idx L) l d) :
    MaxCost ξ J T a w l (c+47234*((l+1)*flat.count (a-L.totalDegree) (w-idx L))+d) := by
  intro n V h
  refine (p n _ h).trans ?_
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  let f := fun r => finrank E (peel L (V r))
  let s := min n 47234
  have e₀ : (∑ r∈range s,f r) ≤ 47234*((l+1)*flat.count (a-L.totalDegree) (w-idx L)) := by
    apply le_trans (b:=∑ _∈range s, (l+1)*flat.count (a-L.totalDegree) (w-idx L))
    · refine sum_le_sum fun r hr => ?_
      have hv := smaller (h _ ((mem_range.mp hr).trans_le (min_le_left ..))).1 hL
      exact (Submodule.finrank_mono hv).trans_eq ((palette_dim ..).trans
        (congrArg ((l+1)*·) (flat.frame_rank _ _ _)))
    rw [sum_const,card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (min_le_right ..)
  have e₁ : (∑ r∈range (n-s),f (s+r)) ≤ d := by
    apply hp (n-s) (fun r => peel L (V (s+r)))
    intro r hr
    have he : s=47234 := by unfold s at *;omega
    refine peel_course (m:=1) ?_ hL (by exact Subset.rfl) hh
    rw [show r+47234*1=s+r by omega]
    exact h _ (by omega)
  have he := sum_range_add f s (n-s)
  rw [Nat.add_sub_of_le (min_le_left n 47234)] at he
  exact he.le.trans (Nat.add_le_add e₀ e₁)

theorem Toll.last (p : Toll ξ J T L a w l c) (hL : L≠0)
    (h : a<L.totalDegree ∨ w < idx L) : MaxCost ξ J T a w l c := by
  intro n V hv
  have he (r) (hr : r∈range n) : finrank E (peel L (V r))=0 := by
    have hbot : peel L (V r) = ⊥ := by
      apply eq_bot_iff.mpr
      intro v hp
      change v=0
      by_contra ht
      obtain ⟨_,_,_⟩ := shrink hp ht (hv r (mem_range.mp hr)).1 hL
      omega
    rw [hbot,finrank_bot]
  simpa only [sum_eq_zero he,Nat.add_zero] using p n V hv

end Pine71.Port
end
end PartP16LabelPeel

section PartP16LabelFloor
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}

def Profitable (a w l m c : ℕ) :=
  w≤a ∧ a≤l ∧ (l+1)*(131071*degFast a w+262144*costFast a w m)+
    1069*((l+1)*derFast a w+poleFast a w)+c < (l+1)*(m*178305*massFast a w)

theorem impossible [CharP k 2130706433] (τ : Swell.Trace ρ fam D S)
    (h : Profitable a w l m c) (hV : MaxCost ((lifted E).comp ρ) jets fam.labels a w l c) :
    False := by
  obtain ⟨hw,hl,h⟩ := h
  rw [←deg_fast hw,←cost_fast hw,←der_fast hw,←pole_fast hw,←mass_fast hw] at h
  let n := m*178305 + D.natDegree*a
  have he := Banner.full_rank τ.positive hw (le_refl a) hl
  have h₀ := Nat.mul_le_mul_right ((l+1)*derBox a w + poleBox a w) τ.short
  have h₁ := Nat.mul_le_mul_left (l+1) (linear_lower a w (131071+D.natDegree) n)
  have h₂ := shelter_rank τ m a w l n
  have h₃ := charge τ (show n=m*178305+D.natDegree*a from rfl) hV
  dsimp only [n] at h₁ h₂ h₃
  linarith only [he,h,h₀,h₁,h₂,h₃]

end Pine71.Port
end
end PartP16LabelFloor
