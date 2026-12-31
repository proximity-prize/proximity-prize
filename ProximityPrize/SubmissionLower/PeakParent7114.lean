import ProximityPrize.SubmissionLower.RevisedGates
import ProximityPrize.SubmissionLower.RibbonAxis
import ProximityPrize.SubmissionLower.RibbonParents
import ProximityPrize.SubmissionLower.RibbonPort
import ProximityPrize.SubmissionLower.FullRebate
import ProximityPrize.SubmissionLower.PeakRedeem7114
import ProximityPrize.SubmissionLower.PeakAllocation7114

section PackRibbonJoint
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {P : Ideal R} {F : R} {d : ℕ} {E : ℚ} {g : Decoders} {w : K} {t : Finset K}
variable {e : Entry} {c : Children N C i j} {a : Bounds}

theorem Batch.payPlane (u : Batch c g w t E e) (s : Selection N G C E L f (Settlement.lane laneNo) i j)
    (ok : Qualified p E height) (hh : h ≤ height) (lo : 1004 ≤ h) (hi : h ≤ 5526)
    (pk : Packet72 g w t h) (fit : Fitted p i base E) (hM : 5411000 ≤ M)
    (hc : Edge72.Checks p.sheet.law.tax) (he : 0 ≤ e.N)
    (through : ∀ J ∈ u.nodes, P ≤ J) (pl : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hq : Plane.fee θ (planeX F) (planeY F)/θ+1 ≤ a.tick)
    (hx : val a.z*e.N ≤ Lines.B*Plane.fee θ (planeX F) (planeY F)) :
    p.sheet.law.AxisPaid a e := by
  apply u.axisPay (ok.service lo hi hh pk s fit hM) he
  intro J hj hd r hr m hm hm' z hz
  have π := u.panel s ok hh lo hi pk fit hM hj hd hr.1
  have hvalid := c.valid J (u.some hj)
  rw [hd] at hvalid
  have hp : Surface J := (hvalid.resolve_left (by simp)).2
  obtain ⟨hf,hm₀,h₁,h₂,h₃⟩ := ok
  have hjc := jetCeiling71_mono hh
  have hjFrame := jetFrame72_mono hh
  have tune : Tuning72 p.sheet.law.phase h := ⟨lo,hi,by omega,by omega,by omega⟩
  have frame := Sheets.frame hf
  have ht : i.hi ≤ 8420 := fit.1.symm.trans_le (hm₀.trans (by decide))
  have cart := Sheets.cartesian (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk tune frame
    (u.subset J hj) (u.onCurve J hj)
  have h₀ := π.reads pl.prime (through J hj pl.mem) pl.free hy
  let B := surfaceSheet J π.size.le (u.fibre J).card
  have hq' := Edge72.sheet (z:=min e.N B.N) h₀ frame cart hr (by exact_mod_cast pl.xy)
    (by exact_mod_cast hy) (surfaceN_nn (projected_dimension π.prime π.size π.seeds true).le)
    (projected_N π.prime π.size π.seeds true) rfl hq (min_le_right _ _) (le_min he B.samples)
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) (val_nn a.z)).trans hx) hc hm hm' hz
  unfold Sheets.Card.q at hq'
  unfold Children.samples Children.loss Children.pay
  rw [hd,if_pos rfl,u.time J hj]
  change _ ≤ (e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/Sheets.norm E)
  rw [←mul_div_assoc]
  exact hq'
end Iris71.Certificate.Corridor.Auction
end
/- AtlasAxisMix71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
theorem axis_zero {A : System} (hp : Parent P true) (ha : Good A) : mixed P [T,A,T] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hs := seed_other hp.seeds
  have hm := generic_dimension slotsT hp.prime (independent_slotsT hp.prime hs)
  rw [hp.size,Fintype.card_fin] at hm
  have hj : dim (P.map (generic slotsT Ω)) ≤ 2 := by omega
  have h₁ := ha.change_system (Generic 1) (generic slotsT Ω)
  have he := mixed_pow (l:=[liftSystem (Generic 1) (generic slotsT Ω) A])
    (by simpa [ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [rotate3 hp.size.le T_good ha T_good,rotate3 hp.size.le ha T_good T_good,
    mixed_slotsT hp.prime hs ((proper1 ha).cons T_good)
      (by simp [hp.size]),List.map_cons,List.map_cons,List.map_nil,T_image,he]
theorem axis_cross (hp : Parent P true) :
    mixed P [«Y»,T,S] = mixed P [«Y»,S,T] :=
  mixed_perm ((repeat_pair T_good S_good).cons jet_good) hp.size.le
    ((List.Perm.swap S T []).cons _)
theorem axis_seed_s (hp : Parent P true) :
    mixed P [S,stageBox,stageBox] = 88024^2*(degreeI P + 2*Lines.B*degreeG P) := by
  have hv := jet_good.mul (T_good.pow 276800)
  rw [other_face,full_seed S_good hv S_good hp.size,
    rotate3 hp.size.le hv S_good S_good,rotate3 hp.size.le S_good S_good hv,
    edge_square hp.prime hp.size (seed_first hp.seeds) hv,
    edge_square hp.prime hp.size (seed_first hp.seeds) S_good,
    rotate3 hp.size.le hv hv S_good,rotate3 hp.size.le hv S_good hv,
    full_seed S_good jet_good T_good hp.size,seeds_right hp.prime hp.size hp.seeds,
    degreeI,degreeG,Lines.B]
  push_cast
  ring
theorem axis_seed_t (hp : Parent P true) :
    mixed P [T,stageBox,stageBox] = 88024^2*(degreeJ P + 2*Lines.A*degreeG P) := by
  have hv := jet_good.mul (S_good.pow 3120000)
  rw [Iris71.Certificate.Corridor.Section.full_face,full_seed T_good hv T_good hp.size,
    rotate3 hp.size.le hv T_good T_good,rotate3 hp.size.le T_good T_good hv,
    axis_zero hp hv,axis_zero hp T_good,
    rotate3 hp.size.le hv hv T_good,rotate3 hp.size.le hv T_good hv,
    full_seed T_good jet_good S_good hp.size,
    rotate3 hp.size.le S_good T_good S_good,rotate3 hp.size.le T_good S_good S_good,
    seeds_left hp.prime hp.size hp.seeds,axis_cross hp,
    degreeJ,degreeG,Lines.A]
  push_cast
  ring
end Iris71.Geo
end
end

/- AtlasAxisIndex71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
theorem axis_subset : «Y» ≤ stageBox := by
  intro f hf
  obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
  apply (box_mem slots).mpr
  exact ⟨h₁,h₂,fun i => (h₃ i).trans (by fin_cases i <;> exact Nat.zero_le _)⟩
theorem axis_double (hp : Parent P true) :
    2*88024*degreeG P ≤ mixed P [S*T,S*T,stageBox] := by
  have hd := hp.size.le
  have hg := S_good.mul T_good
  have he := mixed_mono (repeat_pair hg hg) hd jet_good (show Good stageBox from padded_good ..)
    axis_subset
  rw [rotate3 hd jet_good hg hg,rotate3 hd (show Good stageBox from padded_good ..) hg hg] at he
  apply le_trans _ he
  rw [mixed_mul (repeat_pair hg jet_good) hd S_good T_good,rotate3 hd S_good hg jet_good,
    rotate3 hd T_good hg jet_good,mixed_mul (repeat_pair jet_good S_good) hd S_good T_good,
    mixed_mul (repeat_pair jet_good T_good) hd S_good T_good,
    rotate3 hd T_good jet_good S_good,rotate3 hd S_good jet_good T_good,axis_cross hp,degreeG]
  linarith only [mixed_nonneg (I:=P) ((repeat_pair jet_good S_good).cons S_good) hd,
    mixed_nonneg (I:=P) ((repeat_pair jet_good T_good).cons T_good) hd]
def thirdJet (P : Ideal R) : ℚ := mixed P [«Y»,«Y»,«Y»]/88024^3
theorem axis_index (hp : Parent P true) (h : 0 ≤ degreeG P) :
    thirdJet P * (2*degreeG P) ≤
      (degreeI P + degreeJ P + 2*(Lines.A+Lines.B)*degreeG P)^2 := by
  have hv : Good stageBox := padded_good ..
  have he := prime_index hp.prime hv (S_good.mul T_good) (padded_coords slots Ω Atlas71.Physical.Revised.limits)
    (n:=1) hp.size
  change mixed P [stageBox,stageBox,stageBox] * mixed P [S*T,S*T,stageBox] ≤
    mixed P [S*T,stageBox,stageBox]^2 at he
  rw [mixed_mul (repeat_pair hv hv) hp.size.le S_good T_good,
    axis_seed_s hp,axis_seed_t hp] at he
  have hm := deg_mono P jet_good hv axis_subset
  rw [deg,deg,hp.size] at hm
  have hl := mul_le_mul hm (axis_double hp) (by positivity)
    (mixed_nonneg ((repeat_pair hv hv).cons hv) hp.size.le)
  change mixed P [«Y»,«Y»,«Y»] * _ ≤ mixed P [stageBox,stageBox,stageBox] * _ at hl
  unfold thirdJet
  linarith only [he,hl]
end Iris71.Geo
end
end

/- AtlasAxisSeed71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
theorem axis_dependent (hp : P.IsPrime) (hd : dim P = 2) (hi : seedIdeal P ≠ ⊥) :
    surfaceN P = 0 := by
  let π : MvPolynomial (Fin 2) Ω →ₐ[Ω] R := MvPolynomial.rename (seedSlot slots)
  let W (i : Fin 2) := varied Ω (MvPolynomial.X i : MvPolynomial (Fin 2) Ω)
  have hw (i : Fin 2) : Good (W i) := varied_good _
  have ht : (seedIdeal P).IsPrime := hp.comap _
  have hv := dim_strict (show (⊥ : Ideal (MvPolynomial (Fin 2) Ω)).IsPrime from inferInstance)
    (bot_lt_iff_ne_bot.mpr hi) ht.ne_top
  rw [dim_zero_ideal,Fintype.card_fin] at hv
  have hl : ProperList [W 0,W 1] :=
    ((show ProperList [] from by simp [ProperList]).cons (hw 1)).cons (hw 0)
  have he := projection_drop hp π _ hl hd.le hv
  have eq (i : Fin 2) : carry π (W i) = varied Ω (MvPolynomial.X (seedSlot slots i) : R) := by
    unfold carry W varied π
    rw [Submodule.map_span]
    simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,
      map_one,MvPolynomial.rename_X]
  simp only [List.map_cons,List.map_nil,eq] at he
  rw [surfaceN,S_varied,T_varied]
  exact he
theorem axis_edges (hp : P.IsPrime) (hd : dim P = 2) (hi : seedIdeal P ≠ ⊥) :
    edgeCost S P 1 = surfaceH P ∧ edgeCost T P 1 = surfaceJ P := by
  have hs : mixed P [S,S] = 0 := by rw [S_varied,square_null hp hd.le]
  have ht : mixed P [T,T] = 0 := by rw [T_varied,square_null hp hd.le]
  have hn : mixed P [S,T] = 0 := axis_dependent hp hd hi
  have hn' : mixed P [T,S] = 0 :=
    (mixed_perm (repeat_pair T_good S_good) hd.le (List.Perm.swap _ _ _)).trans hn
  simp only [edgeCost,List.replicate_succ,List.replicate_zero,pow_one,surfaceH,surfaceJ]
  constructor
  · rw [other_face,single_seed S_good (jet_good.mul (T_good.pow _)) S_good hd,
      mixed_plus (proper1 S_good) hd.le jet_good T_good,hs,hn',mul_zero,mul_zero,add_zero,add_zero]
  rw [Iris71.Certificate.Corridor.Section.full_face,single_seed T_good (jet_good.mul (S_good.pow _)) T_good hd,
    mixed_plus (proper1 T_good) hd.le jet_good S_good,ht,hn,mul_zero,mul_zero,add_zero,add_zero]
end Iris71.Geo
end
end

/- AtlasAxisArea71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
def secondJet (P : Ideal R) : ℚ := mixed P [«Y»,«Y»]/88024^2
theorem secondJet_nn (hd : dim P = 2) : 0 ≤ secondJet P :=
  div_nonneg (mixed_nonneg (repeat_pair jet_good jet_good) hd.le) (by positivity)
theorem axis_area (hp : P.IsPrime) (hd : dim P = 2) (hi : seedIdeal P ≠ ⊥) :
    Iris71.Certificate.Corridor.Section.area5 P 2 = secondJet P + 2*Lines.A*surfaceH P + 2*Lines.B*surfaceJ P := by
  have hw : Good stageBox := padded_good ..
  have h₁ := (axis_edges hp hd hi).1
  have h₂ := (axis_edges hp hd hi).2
  simp only [edgeCost,List.replicate_succ,List.replicate_zero,pow_one,surfaceH,surfaceJ] at h₁ h₂
  have he : mixed P [stageBox,stageBox] = mixed P [«Y»,stageBox]+
      3120000*mixed P [S,stageBox]+276800*mixed P [T,stageBox] := by
    conv_lhs => arg 2; lhs; rw [Iris71.Certificate.Corridor.Section.full_face]
    rw [mixed_plus (proper1 hw) hd.le (jet_good.mul (S_good.pow _)) T_good,
      mixed_plus (proper1 hw) hd.le jet_good S_good]
    push_cast
    rfl
  have ht : mixed P [«Y»,stageBox] = mixed P [«Y»,«Y»]+3120000*mixed P [«Y»,S]+276800*mixed P [«Y»,T] := by
    rw [Iris71.Certificate.Corridor.Section.full_face,single_seed jet_good (jet_good.mul (S_good.pow _)) T_good hd,
      mixed_plus (proper1 jet_good) hd.le jet_good S_good,
      mixed_perm (repeat_pair S_good jet_good) hd.le (List.Perm.swap _ _ _)]
    push_cast
    rfl
  rw [Iris71.Certificate.Corridor.Section.area5,deg,hd,secondJet,surfaceH,surfaceJ,Lines.A,Lines.B]
  simp only [List.replicate_succ,List.replicate_zero]
  linarith only [he,ht,h₁,h₂]
end Iris71.Geo
end
end

/- AtlasAxisThin71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
def axisBill (u : ℚ) (P : Ideal R) :=
  u*Census.p*surfaceH P + surfaceN P + 800000*surfaceJ P + 38*secondJet P
theorem bill_loss {u : ℚ} (hd : dim P = 2) (hu : 0 ≤ u) :
    surfaceLoss P ≤ axisBill u P := by
  have hl := mul_nonneg (mul_nonneg hu (show 0 ≤ Census.p by norm_num [Census.p])) (surfaceH_nn hd.le)
  rw [surfaceLoss,axisBill]
  linarith only [hl,secondJet_nn hd]
theorem axis_thin {u : ℚ} (hu : 7 ≤ u) (hp : P.IsPrime) (hd : dim P = 2)
    (hi : seedIdeal P ≠ ⊥) (hj : surfaceJ P ≤ 3490000) (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ axisBill u P := by
  have h₀ : 0 ≤ axisBill u P :=
    (surfaceLoss_nn hd.le).trans (bill_loss hd (by linarith only [hu]))
  have e := axis_edges hp hd hi
  have h₁ := surfaceH_nn hd.le
  have h₂ := surfaceJ_nn hd.le
  have h₃ := secondJet_nn hd
  have h₄ := surfaceN_nn hd.le
  have h₅ := mul_le_mul_of_nonneg_right hu h₁
  unfold axisBill Census.p
  by_cases hn : Nonconstant P 3
  · by_cases ht : pEquation ∈ P
    · rcases Γ.eq_empty_or_nonempty with rfl|⟨v,hv⟩
      · simp only [Finset.card_empty,Nat.cast_zero]; exact h₀
      have hm : P ≤ stamp g s v := fun _ hh => hz v hv _ hh
      have he := graph_minimum hp (d:=1) hd hn ht hm
      rw [e.2,pow_one] at he
      norm_num [p7000] at he
      linarith only [he,hj]
    have he := edge_charge hp (d:=1) hd hi ht hz
    rw [e.1,e.2,pow_one] at he
    norm_num [p7000] at he
    linarith only [he,h₁,h₂,h₃,h₄,h₅]
  have hh := area5_floor hp hd
  rw [axis_area hp hd hi,Lines.A,Lines.B] at hh
  linarith only [hh,single_s hz hn,h₁,h₂,h₃,h₄,h₅]
end Iris71.Geo
end
end

/- AtlasAxisRead71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {J : Ideal R} {Q N D₀ : R}
def AxisRead (P : Ideal R) (F : R) (w : ℚ) : Prop :=
  ∀ Q N D₀, Flow.Probe P F Q N D₀ → Q ∉ P →
    ∀ J : Ideal R, J.IsPrime → dim J = 2 → P ≤ J → Q ∈ J → seedIdeal J = ⊥ →
      ∃ k : Bool, Reading (projected k J) w
theorem axis_read_low (hp : Parent P true) (p : PlaneLaw P F d)
    (hx : planeX F ≤ 5) (hy : planeY F = 1) :
    AxisRead P F (2*degreeG P/θ) := by
  intro Q N D₀ r hn J hj hJ hl hm hi
  have hr := p.proper hp.prime hp.size hp.seeds r.polar hn hj hJ hl hm (projected_N hj hJ hi false)
  have he := (p.exactG hp.size).ge
  rw [hy,Nat.cast_one] at hr he
  have h₀ := p.one_le hp.size (by omega)
  have h₁ := hr.low_degree Dual.slope (by exact_mod_cast (show planeX F ≤ 6 by omega)) he
  refine ⟨false,reading_value ?_ (h₁.trans (le_add_of_nonneg_right zero_le_one))⟩
  unfold θ
  linarith only [h₀]
theorem axis_read_high (hp : Parent P true) (p : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hy' : 2 ≤ planeY F ∨ 4 ≤ planeX F) :
    AxisRead P F (degreeG P/Plane.a θ) := by
  intro Q N D₀ r hn J hj hJ hl hm hi
  have hr := p.proper hp.prime hp.size hp.seeds r.polar hn hj hJ hl hm (projected_N hj hJ hi true)
  refine ⟨true,plane_reading hi p.prime (hl p.mem) p.free hy (hr.high Dual.slope ?_ (p.exactG hp.size).ge)⟩
  exact_mod_cast (show 2 ≤ planeY F ∨ 4 ≤ planeX F by omega)
end Iris71.Geo
end
end

/- AtlasAxisRate71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {J : Ideal R} {w u v a b r : ℚ}
structure AxisRate (w u : ℚ) : Prop where
  positive : 0 < 101/100*w
  ceiling : 101/100*w ≤ 3252
  seven : 7 ≤ u
  pay : 101/100*w ≤ reciprocal (72936*(101/100*w))*u
theorem axis_rate (hv : 1 ≤ v) (ha : v ≤ a) (hb : 0 < b) (hr : 7 ≤ r)
    (h₁ : 101/100*b*a ≤ 3252)
    (h₂ : 101/100*b ≤ reciprocal (72936*(101/100*b*a))*r) :
    AxisRate (b*v) (r*v) := by
  have h₀ : 0 < v := by linarith only [hv]
  have hr' : 0 < r := by linarith only [hr]
  have hl := mul_le_mul_of_nonneg_left ha (show (0:ℚ) ≤ 101/100*b by positivity)
  rw [mul_assoc (101/100:ℚ) b v] at hl
  refine ⟨by positivity,hl.trans h₁,hr.trans (le_mul_of_one_le_right hr'.le hv),?_⟩
  have he := reciprocal_anti (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℚ) ≤ 72936))
  rw [←mul_assoc,←mul_assoc _ r]
  rw [←mul_assoc (101/100:ℚ) b v] at he
  exact mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_right he hr'.le)) h₀.le
theorem axis_rate_tall (hv : 1 ≤ v) (ha : v ≤ 185) :
    AxisRate (v/Plane.a θ) (40*v) := by
  rw [show v/Plane.a θ = 1/Plane.a θ*v by ring]
  apply axis_rate hv ha <;> norm_num [Plane.a,θ,reciprocal,max_def,min_def]
theorem axis_rate_low (hv : 1 ≤ v) (ha : v ≤ 228) :
    AxisRate (2*v/θ) (105*v) := by
  rw [show 2*v/θ = 2/θ*v by ring]
  apply axis_rate hv ha <;> norm_num [θ,reciprocal,max_def,min_def]
theorem axis_rate_front (hv : 1 ≤ v) (ha : v ≤ 93) :
    AxisRate (2*v/θ) (64*v) := by
  rw [show 2*v/θ = 2/θ*v by ring]
  apply axis_rate hv ha <;> norm_num [θ,reciprocal,max_def,min_def]
theorem axis_rate_full (hv : 1 ≤ v) (ha : v ≤ 82) :
    AxisRate (v/Plane.a θ) (34*v) := by
  rw [show v/Plane.a θ = 1/Plane.a θ*v by ring]
  apply axis_rate hv ha <;> norm_num [Plane.a,θ,reciprocal,max_def,min_def]
theorem AxisRate.price (r : AxisRate w u) (hc : c.L ≤ 72936)
    {D : Dual.Sheet} (hd : D.Span c (val 101000000*w)) :
    D.N*Census.scale ≤ u*Census.p*D.H := by
  rw [Dual.Sheet.Span,show val 101000000 = 101/100 by norm_num [val,Certificate.rat,unit]] at hd
  have hw := r.positive
  have hp := r.pay
  have hL : (c.L:ℚ) ≤ 72936 := by exact_mod_cast hc
  have h₁ := reciprocal_anti (mul_le_mul_of_nonneg_right hL hw.le)
  have hu : 0 ≤ u := by linarith only [r.seven]
  have h₂ := hp.trans (mul_le_mul_of_nonneg_right h₁ hu)
  have h₃ : 0 < reciprocal (↑c.L * (101/100*w)) := by
    by_contra! hh
    exact (not_lt_of_ge (h₂.trans (mul_nonpos_of_nonpos_of_nonneg hh hu))) hw
  apply le_of_mul_le_mul_left _ h₃
  rw [←mul_assoc _ D.N _,←mul_assoc _ (u*Census.p) _,←mul_assoc _ u Census.p]
  exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ Census.p_pos.le) D.height)
end Iris71.Geo
end
end

/- AtlasAxisFlat71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {J : Ideal R} {w u : ℚ} {Q N D₀ : R}
theorem axis_piece (pk : Packet72 g s t h) (tc : Tuning72 c h) (pr : c.L ≤ 72936) (sub : Γ ⊆ t)
    (hr : AxisRead P F w) (r : AxisRate w u)
    (p : Flow.Probe P F Q N D₀) (hn : Q ∉ P)
    (hj : J.IsPrime) (hJ : dim J = 2) (hl : P ≤ J) (hm : Q ∈ J)
    (hj' : surfaceJ J ≤ 3490000) (hn' : surfaceN J < p7000)
    (Δ : Finset K) (hΔ : Δ ⊆ Γ) (hz : On g s J Δ) : (Δ.card:ℚ) ≤ axisBill u J := by
  by_cases hi : seedIdeal J = ⊥
  · obtain ⟨k,hk⟩ := hr Q N D₀ p hn J hj hJ hl hm hi
    have hq := r.price pr
      (hk.flat72 hj hJ hi hj' hn' hz pk tc (hΔ.trans sub) pr r.ceiling)
    change _ ≤ u*Census.p*surfaceH J at hq
    apply (sheet_count J hJ.le Δ.card).trans
    rw [surfaceLoss,axisBill]
    linarith only [hq,secondJet_nn hJ]
  exact axis_thin r.seven hj hJ hi hj' hz
def axisPairSum (L : List (Ideal R)) (A B : System) :=
  (L.map (fun J => mixed J [A,B])).sum
theorem axis_list (L : List (Ideal R)) (u : ℚ) :
    (L.map (axisBill u)).sum =
      u*Census.p*(axisPairSum L «Y» S/88024) + axisPairSum L S T +
        800000*(axisPairSum L «Y» T/88024)+38*(axisPairSum L «Y» «Y»/88024^2) := by
  induction L with
  | nil => simp [axisPairSum]
  | cons J L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [axisBill,axisPairSum,surfaceN,surfaceH,surfaceJ,secondJet,List.map_cons,List.sum_cons]
    ring
end Iris71.Geo
end
end

/- AtlasAxisCuts71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {Q N D₀ : R} {k : ℚ} {L : List (Ideal R)}
structure AxisSums (L : List (Ideal R)) (P : Ideal R) (F : R) (k : ℚ) : Prop where
  count : axisPairSum L S T ≤ k*degreeG P
  front : axisPairSum L «Y» S/88024 ≤ k*degreeI P+planeB F*degreeG P
  reverse : axisPairSum L «Y» T/88024 ≤ k*degreeJ P+planeA F*degreeG P
  jets : axisPairSum L «Y» «Y»/88024^2 ≤ k*thirdJet P+planeA F*degreeI P+planeB F*degreeJ P
theorem axis_sums (hp : Parent P true) (r : Flow.Probe P F Q N D₀) (q : Divisor P Q 2 L)
    {v : ℚ} (hx : θ*(planeX F:ℚ) ≤ v) (hy : (planeY F:ℚ)+1 ≤ v) :
    AxisSums L P F (v/θ) := by
  have hd := hp.size.le
  have hy' : (↑(planeY F+1):ℚ) ≤ v := by simpa using hy
  have ht (A B : System) (ha : Good A) (hb : Good B) :
      axisPairSum L A B ≤ v/θ*(mixed P [«Y»,A,B]/88024)+
        ((planeA F:ℚ)*mixed P [S,A,B]+(planeB F:ℚ)*mixed P [T,A,B]) :=
    (q.globals _ _ (repeat_pair ha hb) rfl (budget_good ..) r.polar.budget).trans
      (budget_bound (repeat_pair ha hb) hd hx hy' _ _)
  constructor
  · have hq := ht S T S_good T_good
    rw [seeds_left hp.prime hp.size hp.seeds,seeds_right hp.prime hp.size hp.seeds,
      mul_zero,mul_zero,zero_add,add_zero] at hq
    exact hq
  · have hq := ht «Y» S jet_good S_good
    rw [edge_square hp.prime hp.size (seed_first hp.seeds) jet_good,rotate3 hd T_good jet_good S_good] at hq
    rw [degreeI,degreeG]
    linarith only [hq]
  · have hq := ht «Y» T jet_good T_good
    rw [axis_zero hp jet_good,rotate3 hd S_good jet_good T_good,axis_cross hp] at hq
    rw [degreeJ,degreeG]
    linarith only [hq]
  have hq := ht «Y» «Y» jet_good jet_good
  rw [rotate3 hd S_good jet_good jet_good,rotate3 hd T_good jet_good jet_good] at hq
  rw [thirdJet,degreeI,degreeJ]
  linarith only [hq]
end Iris71.Geo
end
end

/- AtlasAxisBound71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
structure AxisBounds (P : Ideal R) (F : R) : Prop where
  one : 1 ≤ degreeG P
  width : degreeG P ≤ 228
  front : 0 ≤ degreeI P
  reverse : 0 ≤ degreeJ P
  maxI : degreeI P ≤ 1270
  maxJ : degreeJ P ≤ 16480
  seedA : (planeA F:ℚ) ≤ 11800
  paired : (planeA F:ℚ)*degreeG P ≤ 11800*93
  seedB : (planeB F:ℚ) ≤ 183/100*degreeI P
theorem height_axis {b : ℕ} {y : ℚ} (hd : 1 ≤ d)
    (h : (2*θ-θ^2)*((d:ℚ)*b) ≤ y) : (b:ℚ) ≤ 183/100*y := by
  have hb := Nat.cast_nonneg (α:=ℚ) b
  have hk := le_mul_of_one_le_left hb (show (1:ℚ) ≤ d by exact_mod_cast hd)
  unfold θ at h
  linarith only [h,hb,hk]
end Iris71.Geo
end
end
/- AtlasAxisExtra71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {k u : ℚ} {L : List (Ideal R)}
theorem AxisBounds.jets (b : AxisBounds P F) (hp : Parent P true) :
    thirdJet P ≤ 161000000 := by
  have h₀ := degreeG_nn hp
  have hl : 0 ≤ degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P :=
    add_nonneg (add_nonneg b.front b.reverse) (mul_nonneg
      (by norm_num [Lines.A,Lines.B]) h₀)
  have hu : degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P ≤ 17750+89*degreeG P := by
    rw [Lines.A,Lines.B]; linarith only [b.maxI,b.maxJ,h₀,b.width]
  have hh := (axis_index hp h₀).trans (sq_le_sq' (by linarith only [hl,hu]) hu)
  apply le_of_mul_le_mul_right _ (show 0 < 2*degreeG P by linarith only [b.one])
  linarith only [hh,mul_le_mul_of_nonneg_right b.width h₀,b.one]
theorem AxisBounds.jets_high (b : AxisBounds P F) (hp : Parent P true) (ht : 20 ≤ degreeG P) :
    thirdJet P ≤ 100000000 := by
  have h₀ := degreeG_nn hp
  have hl : 0 ≤ degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P :=
    add_nonneg (add_nonneg b.front b.reverse) (mul_nonneg
      (by norm_num [Lines.A,Lines.B]) h₀)
  have hu : degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P ≤ 17750+89*degreeG P := by
    rw [Lines.A,Lines.B]; linarith only [b.maxI,b.maxJ,h₀,b.width]
  have hh := (axis_index hp h₀).trans (sq_le_sq' (by linarith only [hl,hu]) hu)
  apply le_of_mul_le_mul_right _ (show 0 < 2*degreeG P by linarith only [b.one])
  linarith only [hh,mul_le_mul_of_nonneg_right b.width h₀,b.one,ht]
structure AxisExtra (L : List (Ideal R)) : Prop where
  count : axisPairSum L S T ≤ 20520
  reverse : axisPairSum L «Y» T/88024 ≤ 3490000
  jets : axisPairSum L «Y» «Y»/88024^2 ≤ 14700000000
theorem AxisSums.extra (h : AxisSums L P F k) (b : AxisBounds P F)
    (hp : Parent P true) (hk : 0 ≤ k) (hr : k ≤ 90 ∨ k ≤ 135 ∧ 20 ≤ degreeG P ∧ degreeG P ≤ 42) : AxisExtra L := by
  have hs : (planeB F:ℚ) ≤ 2330 := by linarith only [b.seedB,b.maxI]
  rcases hr with hk'|⟨hk',ht,hw⟩
  · constructor
    · exact h.count.trans ((mul_le_mul hk' b.width (degreeG_nn hp) (by norm_num)).trans (by norm_num))
    · linarith only [h.reverse,mul_le_mul hk' b.maxJ b.reverse (by norm_num),
        b.paired]
    linarith only [h.jets,mul_le_mul hk' (b.jets hp)
      (show 0 ≤ thirdJet P from div_nonneg
        (mixed_nonneg ((repeat_pair jet_good jet_good).cons jet_good) hp.size.le) (by norm_num)) (by norm_num),
      mul_le_mul b.seedA b.maxI b.front (by norm_num),mul_le_mul hs b.maxJ b.reverse (by norm_num)]
  · constructor
    · exact h.count.trans ((mul_le_mul hk' hw (degreeG_nn hp) (by norm_num)).trans (by norm_num))
    · linarith only [h.reverse,mul_le_mul hk' b.maxJ b.reverse (by norm_num),
        b.paired]
    linarith only [h.jets,mul_le_mul hk' (b.jets_high hp ht)
      (show 0 ≤ thirdJet P from div_nonneg
        (mixed_nonneg ((repeat_pair jet_good jet_good).cons jet_good) hp.size.le) (by norm_num)) (by norm_num),
      mul_le_mul b.seedA b.maxI b.front (by norm_num),mul_le_mul hs b.maxJ b.reverse (by norm_num)]
theorem AxisExtra.total (e : AxisExtra L) (h : AxisSums L P F k) (hu : 0 ≤ u) :
    (L.map (axisBill u)).sum ≤
      u*Census.p*(k*degreeI P+planeB F*degreeG P)+3500000000000 := by
  rw [axis_list]
  linarith only [e.count,e.reverse,e.jets,
    mul_le_mul_of_nonneg_left h.front (mul_nonneg hu Census.p_pos.le)]
end Iris71.Geo
end
end

/- AtlasAxisSum71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {w u v : ℚ} {L : List (Ideal R)} {J : Ideal R}
theorem AxisExtra.piece (a : AxisExtra L) (hd : ∀ J ∈ L, dim J = 2) (hj : J ∈ L) :
    surfaceJ J ≤ 3490000 ∧ surfaceN J < p7000 := by
  constructor
  · have h₀ := list_bound (f:=fun C => mixed C [«Y»,T]) hj
      (fun C hc => mixed_nonneg (repeat_pair jet_good T_good) (hd C hc).le)
    exact (div_le_div_of_nonneg_right h₀ (by norm_num : (0:ℚ) ≤ 88024)).trans a.reverse
  have h₀ := list_bound (f:=fun C => mixed C [S,T]) hj
    (fun C hc => mixed_nonneg (repeat_pair S_good T_good) (hd C hc).le)
  exact (h₀.trans a.count).trans_lt (by norm_num [p7000])
theorem axis_sum (hp : Parent P true) (pk : Packet72 g s t h) (tc : Tuning72 c h)
    (pr : c.L ≤ 72936) (sub : Γ ⊆ t) (onP : On g s P Γ)
    (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) (hn : ParentProbe P F)
    (b : AxisBounds P F) (hr : AxisRead P F w) (r : AxisRate w u)
    (hx : θ*(planeX F:ℚ) ≤ v) (hy' : (planeY F:ℚ)+1 ≤ v) (hv : v/θ ≤ 90 ∨ v/θ ≤ 135 ∧ 20 ≤ degreeG P ∧ degreeG P ≤ 42) :
    (Γ.card:ℚ) ≤ u*Census.p*(v/θ*degreeI P+planeB F*degreeG P)+3500000000000 := by
  obtain ⟨Q,N,D₀,a,hn⟩ := hn hy
  obtain ⟨L,hL⟩ := proper_cut hp.prime hn (show dim P = 2+1 from hp.size)
  have hs := axis_sums hp a hL hx hy'
  have h₀ : 0 ≤ v := by linarith only [hy',Nat.cast_nonneg (α:=ℚ) (planeY F)]
  have he := hs.extra b hp (div_nonneg h₀ θ_pos.le) hv
  apply le_trans _ (he.total hs (by linarith only [r.seven]))
  have hl := div_sum hL hp.prime hp.size hn onP
    (fun x hx' => a.eval p.free g s x (onP x hx' _ p.mem)) (x:=1) zero_le_one
    (price:=axisBill u)
  rw [one_mul] at hl
  apply hl
  intro J hJ Δ hΔ hz
  obtain ⟨hj,hj₁,hj₂,hj₃⟩ := hL.has J hJ
  obtain ⟨ht,hk⟩ := he.piece (fun M hM => (hL.has M hM).2.2.2) hJ
  rw [one_mul]
  exact axis_piece pk tc pr sub hr r a hn hj hj₃ hj₁ hj₂ ht hk Δ hΔ hz
end Iris71.Geo
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ}

structure Fence72 (r : Entry) (P : Ideal R) (E : ℚ) : Prop where
  par : Parent P true
  size : 10751/1000 ≤ E
  degree : r.G = E*degreeG P
  front : E*degreeI P = 4*Lines.B*(r.H-r.G/2)
  back : E*degreeJ P = 4*Lines.A*(r.J-r.G/2)
  left : r.H ≤ 1460
  right : r.J ≤ 1460
  wide : 1595/100 ≤ E ∨ (r.H ≤ 207 ∧ r.J ≤ 207 ∧
    (Iris71.Geo.Classified .full P → r.G ≤ 75) ∧ (Iris71.Geo.Classified .front P → r.H ≤ 64))
  full : Iris71.Geo.Classified .full P → r.G ≤ 365
  first : Iris71.Geo.Classified .front P → r.H ≤ 640
  second : Iris71.Geo.Classified .back P → r.J ≤ 640

namespace Fence72
variable (a : Fence72 r P E)
include a

theorem bound (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) :
    AxisBounds P F ∧ planeA F ≤ 11000 ∧ planeB F ≤ 2000 ∧ degreeG P ≤ 185 := by
  have ha := height_axis p.pos (p.lowerJ a.par.prime a.par.size hv)
  have hb := height_axis p.pos (p.lowerI a.par.prime a.par.size hv)
  have hi : 0 ≤ degreeI P := by linarith only [hb,Nat.cast_nonneg (α:=ℚ) (planeB F)]
  have hj : 0 ≤ degreeJ P := by linarith only [ha,Nat.cast_nonneg (α:=ℚ) (planeA F)]
  have hg := p.one_le a.par.size hy
  have h₀ : 0 ≤ degreeG P := by linarith only [hg]
  have hd := a.degree
  have h₁ := a.front
  have h₂ := a.back
  norm_num [Lines.A,Lines.B] at h₁ h₂
  have hl : degreeG P ≤ 185 ∧ degreeI P ≤ 1270 ∧ degreeJ P ≤ 16480 := by
    rcases a.wide with he|⟨hh,hj',_⟩
    · have hs := mul_le_mul_of_nonneg_right he h₀
      have ht := mul_le_mul_of_nonneg_right he hi
      have hu := mul_le_mul_of_nonneg_right he hj
      constructor
      · linarith only [ht,h₁,a.left,hd,hs,hi]
      constructor
      · linarith only [ht,h₁,a.left,hd,hs,h₀]
      linarith only [hu,h₂,a.right,hd,hs,h₀]
    have hs := mul_le_mul_of_nonneg_right a.size h₀
    have ht := mul_le_mul_of_nonneg_right a.size hi
    have hu := mul_le_mul_of_nonneg_right a.size hj
    constructor
    · linarith only [ht,h₁,hh,hd,hs,hi]
    constructor
    · linarith only [ht,h₁,hh,hd,hs,h₀]
    linarith only [hu,h₂,hj',hd,hs,h₀]
  have hm : (planeA F:ℚ) ≤ 11000 ∧ (planeA F:ℚ)*degreeG P ≤ 11800*93 := by
    by_cases h : 500 ≤ planeA F
    · have hx : (planeA F:ℚ) ≤ 11000 ∧ degreeG P ≤ 93 := by
        rcases a.wide with he|⟨_,hj',_⟩
        · have hs := mul_le_mul_of_nonneg_right he h₀
          have hu := mul_le_mul_of_nonneg_right he hj
          constructor <;> linarith only [hu,h₂,a.second (p.back h),hd,hs,h₀,hj,ha]
        have hs := mul_le_mul_of_nonneg_right a.size h₀
        have hu := mul_le_mul_of_nonneg_right a.size hj
        constructor <;> linarith only [hu,h₂,hj',hd,hs,h₀,hj,ha]
      exact ⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
    have hz : (planeA F:ℚ) ≤ 500 := by exact_mod_cast (show planeA F ≤ 500 by omega)
    exact ⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
  refine ⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
    by exact_mod_cast hm.1,?_,hl.1⟩
  by_cases h : 18 ≤ planeB F
  · have hs := mul_le_mul_of_nonneg_right a.size h₀
    have ht := mul_le_mul_of_nonneg_right a.size hi
    have hf := a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
    have hu : (planeB F:ℚ) ≤ 2000 := by linarith only [hb,hf,h₁,ht,hd,hs,h₀]
    exact_mod_cast hu
  omega

end Fence72
end Iris71.Certificate.Corridor.Section
end
end
/- AtlasAxisRoom71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {a b v u k i y : ℚ}
structure AxisRoom (v i y : ℚ) : Prop where
  one : 1 ≤ v
  front : 0 ≤ i
  spare : 149/20*v ≤ y
  price : i ≤ 17/20*(y-149/20*v)
theorem AxisRoom.low (q : AxisRoom v i y) : 7 ≤ y :=
  by linarith only [q.one,q.spare]
theorem AxisRoom.prod (q : AxisRoom v i y) : v*i ≤ 29/1000*y^2 := by
  have hv : 0 ≤ v := by linarith only [q.one]
  linarith only [mul_le_mul_of_nonneg_left q.price hv,sq_nonneg (y-149/10*v),sq_nonneg y]
theorem axis_base (hv : 1 ≤ v) (hy : 10751/2000*v ≤ y)
    (hi : i ≤ 1171/1000*(y-10751/2000*v)) (hb : b ≤ 18)
    (h : u*Census.scale ≤ 40*v*Census.p*(2/θ*i+b*v)+3500000000000) :
    u ≤ val 8400*(y+35)*y := by
  have hv' : 0 ≤ v := by linarith only [hv]
  have hy' : 0 ≤ y := by linarith only [hv,hy]
  have hm : 2/θ*i+b*v ≤ 714/100*y-203/10*v := by
    rw [θ];linarith only [mul_le_mul_of_nonneg_right hb hv',hy,hi,hv']
  have hp := mul_le_mul_of_nonneg_left hm hv'
  norm_num [val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
  linarith only [h,hp,sq_nonneg (714*y-4060*v),hy,hv,(show (50:ℚ) ≤ 2*y^2 by nlinarith only [hv,hy])]
theorem axis_short (hv : 1 ≤ v) (hv' : v ≤ 12) (hy : 10751/2000*v ≤ y)
    (hi : i ≤ 1171/1000*(y-10751/2000*v)) (hn : 0 ≤ i) (hb : b ≤ 183/100*i) (hk : k ≤ 25)
    (h : u*Census.scale ≤ 34*v*Census.p*(k*i+b*v)+3500000000000) :
    u ≤ val 6000000*y := by
  have hv₀ : 0 ≤ v := by linarith only [hv]
  have hm : k*i+b*v ≤ 47*i := by
    have h₀ := mul_le_mul_of_nonneg_right hb hv₀
    linarith only [mul_le_mul_of_nonneg_right hk hn,h₀,mul_le_mul_of_nonneg_right hv' hn,hn]
  have hp := mul_le_mul hm hv' hv₀ (by linarith only [hn])
  norm_num [val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
  linarith only [h,hp,hy,hi,hv]
end Iris71.Geo
end
end

/- AtlasAxisHeavy71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {a b v u k i y n x : ℚ}
theorem axis_heavy (q : AxisRoom v i y) (hx : y ≤ x)
    (h : n*Census.scale ≤ u*v*Census.p*(k*i+b*v)+3500000000000)
    (h₁ : u*(k*i+b*v) ≤ (380+167*v)*i) :
    n ≤ val 157*(x+38)^2*y := by
  have hv : 0 ≤ v := by linarith only [q.one]
  have hy : 0 ≤ y := by linarith only [q.low]
  have ht : 380+167*v ≤ 45/2*(x+38)-470 := by linarith only [q.spare,hx,hv]
  have hp := mul_le_mul_of_nonneg_left h₁ hv
  have h₂ := mul_le_mul ht q.prod (mul_nonneg hv q.front) (by linarith only [hx,hy])
  have h₃ : y^2 ≤ (x+38)*y := by
    linarith only [mul_le_mul_of_nonneg_right hx hy,hy]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by linarith only [hx,hy] : 0 ≤ x+38)
  have h₅ : 14175 ≤ (x+38)^2*y := by
    have hh : (45:ℚ) ≤ x+38 := by linarith only [q.low,hx]
    have he : (45:ℚ)^2 ≤ (x+38)^2 := sq_le_sq' (by linarith only [hh]) hh
    exact (show (14175:ℚ) ≤ 45^2*7 by norm_num).trans
      (mul_le_mul he q.low (by norm_num) (sq_nonneg _))
  norm_num [val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
  linarith only [h,hp,h₂,h₄,h₅,show (49:ℚ) ≤ y^2 by nlinarith only [q.low]]
theorem AxisRoom.medium (q : AxisRoom v i y) (hb : b ≤ 183/100*i)
    (h : n*Census.scale ≤ 34*v*Census.p*(2/θ*i+b*v)+3500000000000) (hx : y ≤ x) :
    n ≤ val 157*(x+38)^2*y := by
  apply axis_heavy q hx h
  have hv : 0 ≤ v := by linarith only [q.one]
  rw [θ]
  linarith only [q.front,mul_le_mul_of_nonneg_right q.one q.front,mul_le_mul_of_nonneg_right hb hv, mul_nonneg hv q.front]
theorem AxisRoom.large (q : AxisRoom v i y) (hb : b ≤ 183/100*i)
    (h : n*Census.scale ≤ 34*v*Census.p*((v+1)/θ*i+b*v)+3500000000000) (hx : y ≤ x) :
    n ≤ val 157*(x+38)^2*y := by
  apply axis_heavy q hx h
  have hv : 0 ≤ v := by linarith only [q.one]
  rw [θ]
  linarith only [q.front,mul_le_mul_of_nonneg_right hb hv, mul_nonneg hv q.front]
end Iris71.Geo
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Fence72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {φ : Phase}

theorem proper (a : Fence72 r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (pk : Packet72 g w t h) (tc : Tuning72 φ h) (pr : φ.L ≤ 72936)
    (sub : Γ ⊆ t) (hon : On g w P Γ) (cnt : r.N*Census.scale ≤ Γ.card)
    (high : val 6000000*r.H < r.N) :
    (r.N ≤ val 8400*(r.H+35)*r.H) ∨
    ((Iris71.Geo.Classified .full P ∨ Iris71.Geo.Classified .front P) ∧
      ∀ x ≥ r.H, r.N ≤ val 157*(x+38)^2*r.H) := by
  obtain ⟨b,_,_,ht⟩ := a.bound hv p hy
  have hf := a.front
  norm_num [Lines.B] at hf
  have hg := a.degree
  have h₀ : 0 ≤ degreeG P := by linarith only [b.one]
  have h₁ := mul_le_mul_of_nonneg_right a.size h₀
  have h₂ := mul_le_mul_of_nonneg_right a.size b.front
  have hm : 10751/2000*degreeG P ≤ r.H := by linarith only [hf,hg,h₁,h₂,b.front]
  have he : degreeI P ≤ 1171/1000*(r.H-10751/2000*degreeG P) := by
    linarith only [hf,hg,h₁,h₂,b.front]
  have room' (h : 1595/100 ≤ E) : AxisRoom (degreeG P) (degreeI P) r.H := by
    have hs := mul_le_mul_of_nonneg_right h h₀
    have hu := mul_le_mul_of_nonneg_right h b.front
    refine ⟨b.one,b.front,?_,?_⟩ <;> linarith only [hf,hg,hs,hu,h₀,b.front]
  have rd := axis_read_high a.par p hy (by by_cases hf : planeY F = 1 <;> [exact .inr (hx hf);omega])

  by_cases h : 2 ≤ planeY F ∨ 6 ≤ planeX F
  · have hc := p.full (h.imp_right fun u => Or.inl ⟨hy,u⟩)
    have hv' : degreeG P ≤ 23 := by
      rcases a.wide with he'|hs
      · linarith only [mul_le_mul_of_nonneg_right he' h₀,a.full hc,hg]
      linarith only [h₁,hg,hs.2.2.1 hc]
    have hfc := p.fee_le a.par.size
    have hy' := (Dual.slope.le_fee (by exact_mod_cast p.xy)).trans hfc
    have hx' : θ*(planeX F:ℚ) ≤ degreeG P+1 := by
      unfold Plane.fee at hfc
      linarith only [hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
    have hk : (degreeG P+1)/θ ≤ 90 := by rw [θ];linarith only [hv']
    have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) (Or.inl hk))
    rcases a.wide with h₃|h₃
    · exact .inr ⟨.inl hc,fun _ h => (room' h₃).large b.seedB hs h⟩
    have hu : degreeG P ≤ 7 := by linarith only [h₁,hg,h₃.2.2.1 hc]
    exact (not_le.mpr high (axis_short b.one (by linarith only [hu]) hm he b.front b.seedB
      (by unfold θ; linarith only [hu]) hs)).elim
  have hx' : θ*(planeX F:ℚ) ≤ 2 := by
    unfold θ
    linarith only [show (planeX F:ℚ) ≤ 5 by exact_mod_cast (show planeX F ≤ 5 by omega)]
  have hy' : (planeY F:ℚ)+1 ≤ 2 := by rw [show planeY F = 1 by omega];norm_num
  have hk : 2/θ ≤ 90 := by norm_num [θ]
  by_cases hb : planeB F ≤ 18
  · exact .inl (axis_base b.one hm he (by exact_mod_cast hb)
      (cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_tall b.one ht) hx' hy' (Or.inl hk))))
  have hc := p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
  have hv' : degreeG P ≤ 82 := by
    rcases a.wide with he'|hs
    · linarith only [(room' he').spare,a.first hc,mul_le_mul_of_nonneg_right he' h₀,
        hg,hf,h₂,b.front]
    linarith only [hm,hs.2.2.2 hc]
  have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one hv') hx' hy' (Or.inl hk))
  rcases a.wide with h₃|h₃
  · exact .inr ⟨.inr hc,fun _ h => (room' h₃).medium b.seedB hs h⟩
  exact (not_le.mpr high (axis_short b.one (by linarith only [hm,h₃.2.2.2 hc]) hm he b.front b.seedB
    (by norm_num [θ]) hs)).elim
end Iris71.Certificate.Corridor.Section.Fence72
end
end

end

section
set_option autoImplicit false
set_option maxRecDepth 58000
set_option maxHeartbeats 300000000
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (Family)
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
variable {E : ℚ} {D : Certificate.Interval.Terms E}

theorem second_grows (F : R) : secondPane.rate F ≤ secondProjection.rate F := by
  rw [second_eq,Projection.rate,seed_wt]
  change _ ≤ 3/4 * intrinsic F + (planeA F:ℚ)*88024 / (4*((3119999:ℕ)+1:ℚ))
  apply add_le_add le_rfl
  rw [show (planeA F:ℚ) / (4*Dual.A) = (planeA F:ℚ) * (1/(4*Dual.A)) by ring,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num [Dual.A]) (Nat.cast_nonneg _)

def Eligible72 (v : Family) (P : Ideal R) := Admissible72 v P ∧ (v = .back → Classified .back P)

theorem Eligible72.screens {v : Family} (hv : Eligible72 v P)
    (g : D.g.Y = topRate) (h : D.h.Y = halfTop) :
    (v.strongG → baseProjection.Screen D.g P) ∧
    (v.strongH → firstProjection.lens.Screen D.h P) ∧
    (v.strongJ → secondProjection.lens.Screen D.h P) := by
  cases v with
  | full =>
    have f : Classified .full P := hv.1
    rcases f with he|⟨F,d,q,ht⟩
    · contradiction
    exact ⟨fun _ => ⟨F,d,q,g.le.trans ht⟩,
      fun _ => ⟨F,d,q,h.le.trans ((top_half (l:=firstPane) ht).trans (first_grows F))⟩,
      fun _ => ⟨F,d,q,h.le.trans ((top_half (l:=secondPane) ht).trans (second_grows F))⟩⟩
  | front =>
    have f : Classified .front P := hv.1
    rcases f with he|⟨F,d,q,ht⟩
    · contradiction
    exact ⟨by simp [Family.strongG],fun _ => ⟨F,d,q,h.le.trans (le_trans ht (first_grows F))⟩,
      by simp [Family.strongJ]⟩
  | back =>
    rcases hv.2 rfl with he|⟨F,d,q,ht⟩
    · contradiction
    exact ⟨by simp [Family.strongG],by simp [Family.strongH],
      fun _ => ⟨F,d,q,h.le.trans (le_trans ht (second_grows F))⟩⟩
  | weak | base => simp [Family.strongG,Family.strongH,Family.strongJ]

variable {G C M : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (Dual.val M)}
variable {z s c b Q : ℚ} {κ : Type} {I : Finset κ} {w t n : κ → ℚ} {U : Motion}

theorem WindowSurvey.tightRight (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : secondProjection.lens.TightSource N C U tab I w t n) :
    U.Timed (secondProjection.lens.cutoff U) 5 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_,h.sectioned
    ⟨orderT,alignT,rfl⟩ ss.box ss.massWitness⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.reverseSynchronized hi hR
    exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,.right q.four hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩
  · obtain ⟨j,d,hj,he,u⟩ := ss.right.layer i hi hR
    exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,.same u.four,
      h.layer J hJ hpos i hi hR j d hj he u⟩

end Iris71.Geo
end
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical

def AtTick (M : ℕ) (i : Bin) (p : Sheet) (F : Motion) (cut : ℚ) (mode : ℕ)
    (a : Span → ℕ) (factor : ℕ) (xx : ℕ → ℕ) : Prop :=
  ∀ {L : Layers (value M)} {I : Finset (Ideal R)} {w t n : Ideal R → ℚ},
    PayTable L 8192 100000000 (maxClock i xx) →
    F.Timed cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo) →
    ∀ j ≤ p.n, a (p.row j) < factor * (p.row j).C →
      AtMass I w t (value (a (p.row j))) (value (p.tick j + 1))

def OuterTick (M : ℕ) (i : Bin) (p : Sheet) (E : ℚ) (xx : ℕ → ℕ) : Prop :=
  ∀ {L : Layers (value M)} {I : Finset (Ideal R)} {w t : Ideal R → ℚ},
    PayTable L 8192 100000000 (maxClock i xx) →
    CoarseSource L (value 215000) (value i.gap) (E*Dual.V) I w t →
    ∀ j ≤ p.n, AtMass I w t (value (p.row j).C) (value (p.tick j + 1))

def backMotion (q : Motion) : Motion := {q with gain := 1000/1000}

theorem AtTick.reverse {M : ℕ} {i : Bin} {p : Sheet} {F : Motion} {xx : ℕ → ℕ}
    (h : AtTick M i p F (firstProjection.lens.cutoff F) 5 Span.H 1 xx)
    (hone : F.gain = 1000/1000) :
    AtTick M i p (backMotion F) (secondProjection.lens.cutoff (backMotion F)) 5 Span.J 1 xx := by
  have eq : backMotion F = F := by unfold backMotion; rw [← hone]
  rw [eq]
  intro L I w t n hp ht j hj hh
  have hj' : (p.row j).H ≤ (p.row j).J := le_max_left _ _
  exact (h hp ht j hj (lt_of_le_of_lt hj' hh)).mono (val_le.mpr hj') le_rfl

structure TickBook {E : ℚ} (M : ℕ) (i : Bin) (p : Sheet)
    (a b : Iris71.Certificate.Interval.Terms E) (xx : ℕ → ℕ) : Prop where
  highG : b.g.Y = topRate
  highH : b.h.Y = halfTop
  fg : b.g.f = 3/100
  fh : b.h.f = 303/10000
  budget : b.g.A = a.g.A
  limit : b.g.L = a.g.L
  full : AtTick M i p b.g (baseProjection.cutoff b.g) 3 Span.G 2 xx
  strong : AtTick M i p b.h (firstProjection.lens.cutoff b.h) 5 Span.H 1 xx
  reverse : AtTick M i p (backMotion b.h) (secondProjection.lens.cutoff (backMotion b.h))
    5 Span.J 1 xx
  weak : AtTick M i p a.g (baseProjection.cutoff a.g) 3 Span.g 2 xx
  half : AtTick M i p a.h (firstProjection.lens.cutoff a.h) 5 Span.h 1 xx
  outer : OuterTick M i p E xx

theorem Trail.atTick {M d h : ℕ} {i : Bin} {p : Sheet}
    {v : Trail} {rt pt xx : ℕ → ℕ} {u : Span → ℕ}
    {F : Motion} {cut : ℚ} {cfg : DualRate} {mode : ℕ}
    (hi : i.check = true) (hD : d = if mode = 3 then 2 else 3)
    (hR : Roots 8192 100000000 (d+1) rt pt)
    (hC : cfg.Valid F 100000000 cut) (audit : v.test i M d u h cfg rt pt xx p = true) :
    AtTick M i p F cut mode u h xx := by
  intro L I w t N hx H j hj hcap
  simp only [Trail.test,Bool.and_eq_true] at audit
  obtain ⟨hc,hx₀⟩ := audit
  have hit := allN_eq.mp hx₀ j (Nat.lt_succ_of_le hj)
  rw [ite_eq_left hcap] at hit
  obtain ⟨hs,hδ,hδs⟩ := span_limits hi
  exact Ribbon.Store.pay (m:=config i d) H hD hs hδ hδs hR hx hC hc hit

theorem Bundle72.onOuter {E : ℚ} {a : Interval.Terms E} {i : Bin} {p : Sheet}
    {M : ℕ} {xx : ℕ → ℕ} {v : Bundle72} (h : v.outer M i p a.hl xx = true) :
    OuterTick M i p E xx := by
  intro L I w t hx H j hj
  have hit := allN_eq.mp h j (Nat.lt_succ_of_le hj)
  simp only [Bool.and_eq_true] at hit
  obtain ⟨hz,hp⟩ := hit
  rw [←a.hc.heavy,←a.hc.volume] at H
  have hw := Ribbon.Store.payOuter H Ribbon.Store.average hx a.hv hp
  exact fun J hJ hpos hmass =>
    (val_le.mpr (of_decide_eq_true hz)).trans (hw J hJ hpos hmass)

def Correct {E : ℚ} (a b : Interval.Terms E) : Prop :=
  Gates72 a ∧ a.g.f = 3/100 ∧ a.h.f = 303/10000 ∧ b.g.Y = topRate ∧ b.h.Y = halfTop ∧
    b.g.f = 3/100 ∧ b.h.f = 303/10000 ∧ b.g.A = a.g.A ∧ b.g.L = a.g.L

theorem Stamped.onSheet {k M : ℕ} {E : ℚ} {a b : Interval.Terms E}
    {i : Bin} {p : Sheet} {d : Docket} (r : Stamped k M i p a b d)
    (hi : i.check = true) (hc : Correct a b) (hone : b.h.gain = 1000/1000) :
    TickBook M i p a b (d.parcel.cap i) := by
  obtain ⟨u,hu⟩ := r
  simp only [Bundle72.test,Bool.and_eq_true] at hu
  obtain ⟨⟨⟨⟨⟨⟨hG,hH⟩,hg⟩,hh⟩,ho⟩,_⟩,_⟩ := hu
  obtain ⟨_,_,_,yg,yh,fg,fh,ha,hl⟩ := hc
  exact ⟨yg,yh,fg,fh,ha,hl,
    Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic b.gv hG,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic b.hv hH,
    AtTick.reverse (Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic b.hv hH) hone,
    Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic a.gv hg,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic a.hv hh,
    Bundle72.onOuter (a:=a) ho⟩
variable {M C G k f : ℕ} {E : ℚ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {i j : Iris71.Certificate.Corridor.Bin} {p : Sheet} {a b : Iris71.Certificate.Interval.Terms E} {xx : ℕ → ℕ} {P : Ideal R}
variable {I : Finset (Ideal R)} {t w : Ideal R → ℚ}

theorem takeTick {cost z : ℕ} (h : AtMass I w t (value cost) (value (z+1)))
    (hp : P ∈ I) (ht : t P ≤ value z) : w P ≤ value cost :=
  h.single (val_nn _) hp (ht.trans_lt (rat_lt (by decide) (Nat.lt_succ_self z)))

theorem AtTick.single {F : Motion} {cut : ℚ} {mode factor j : ℕ} {u : Span → ℕ}
    {n : Ideal R → ℚ} (c : AtTick M i p F cut mode u factor xx)
    (hx : PayTable L 8192 100000000 (maxClock i xx))
    (s : F.Timed cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo))
    (hp : P ∈ I) (hj : j ≤ p.n) (ht : t P ≤ value (p.tick j))
    (h : w P ≤ factor * value (p.row j).C) : w P ≤ value (u (p.row j)) := by
  rcases lt_or_ge (u (p.row j)) (factor * (p.row j).C) with he|he
  · exact takeTick (c hx s j hj he) hp ht
  apply h.trans
  rw [← show value (factor * (p.row j).C) = factor * value (p.row j).C by
    unfold value rat; rw [Nat.cast_mul,mul_div_assoc]]
  exact val_le.mpr he

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual Iris71.Certificate Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open scoped Classical
variable {M C G k f : ℕ} {E : ℚ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {i j : Iris71.Certificate.Corridor.Bin} {p : QuotePanel} {a b : Iris71.Certificate.Interval.Terms E} {xx : ℕ → ℕ} {P : Ideal R}
variable {I : Finset (Ideal R)} {row : Ideal R → Entry} {ax : Ideal R → Bool}
variable {v : Family}

theorem Register.single (reg : Register N C E i I ax row) (hp : P ∈ I) :
    Register N C E i {P} ax row := by
  have hsub : ({P} : Finset (Ideal R)) ⊆ I := singleton_subset_iff.mpr hp
  exact ⟨fun P h => reg.time P (hsub h),fun P h => reg.stop P (hsub h),
    fun P h => reg.samples P (hsub h),fun P h => reg.idle P (hsub h),
    fun P h => reg.parent P (hsub h),fun P h => reg.start P (hsub h),
    fun P h => reg.jet P (hsub h),fun P h => reg.first P (hsub h),fun P h => reg.second P (hsub h)⟩

theorem Register.tick {lanes : List Iris71.Certificate.Corridor.Bin} (reg : Register N C E i I ax row) (hp : P ∈ I) (hn : P ≠ ⊥)
    (s : Selection N G C E L f lanes i j)
    (hc : TickBook M i p.sheet a b xx) (hx : PayTable L 8192 100000000 (maxClock i xx))
    (inv : Lens.Invoices a.g I id (fun J => (row J).N))
    (hg : Gates72 a) (fg : a.g.f = 3/100) (fh : a.h.f = 303/10000)
    (hv : Eligible72 v P) (o : Section.OpenGroup p (row P))
    (low : (row P).G/2 ≤ (row P).H)
    (sG : v.strongG → baseProjection.Rebates b.g {P} id (fun J => (row J).G))
    (sH : v = .full → firstProjection.lens.Rebates b.h {P} id (fun J => (row J).H))
    (wG : v.useG → baseProjection.Rebates a.g {P} id (fun J => (row J).G) ∨
      ∀ j ≤ p.sheet.n, 2*(p.sheet.row j).C ≤ (p.sheet.row j).g)
    (wH : v.useH → firstProjection.lens.Rebates a.h {P} id (fun J => (row J).H)) :
    Section.CapsAt p (Section.WithGrade (row P) v) := by
  have nn : 0 ≤ (row P).H := by
    rw [reg.first P hp hn]
    exact firstProjection.actual_nn s.survey.scale.large (reg.parent P hp hn)
  have cost : (3:ℚ)/100*(row P).G ≤ (row P).N ∧
      303/10000*(row P).H ≤ (row P).N ∧ 303/10000*(row P).J ≤ (row P).N := by
    have hi := o.2.2.1
    have hj := o.2.2.2
    norm_num [Dual.val,Dual.unit,rat] at hi hj
    exact ⟨by linarith only [low,hi],by linarith only [nn,hi],hj.le⟩
  have single := reg.single hp
  have sub : ({P} : Finset (Ideal R)) ⊆ I := singleton_subset_iff.mpr hp
  have hz {F : Motion} (hl : F.L = a.g.L) (ha : F.A = a.g.A) :
      Lens.Invoices F {P} id (fun J => (row J).N) := by
    intro U hu hq hsmall hcost J hJ hmem
    rw [ha]
    rw [hl] at hcost
    exact inv U hu hq hsmall hcost J (hJ.trans sub) hmem
  have mv := hv.1.directions hg
  have sv := hv.screens (D:=b) hc.highG hc.highH
  have right : secondProjection.lens.Compatible (backMotion b.h) E :=
    ⟨b.hc.size,b.hc.heavy,b.hc.volume,b.hc.threshold,b.hc.staticCost⟩
  have sho := s.survey
  have outerH := reg.outer sho s.located.valid firstProjection Entry.H sho.left reg.first
    (fun J hJ he => (reg.idle J hJ he).2.1)
  have outerJ := reg.outer sho s.located.valid secondProjection Entry.J sho.right reg.second
    (fun J hJ he => (reg.idle J hJ he).2.2)
  intro j hj ht
  change (row P).t ≤ value (p.sheet.tick j) at ht
  have hH : (row P).H ≤ value (p.sheet.row j).C := takeTick (hc.outer hx outerH j hj) hp ht
  have hJ : (row P).J ≤ value (p.sheet.row j).C := takeTick (hc.outer hx outerJ j hj) hp ht
  have hG : (row P).G ≤ (↑(2:ℕ):ℚ) * value (p.sheet.row j).C := by
    norm_num;linarith only [low,hH]
  have hH' := hH.trans_eq (one_mul _).symm
  have hJ' := hJ.trans_eq (one_mul _).symm
  have here : P ∈ ({P} : Finset (Ideal R)) := mem_singleton_self _
  refine ⟨?_,?_,?_,?_,?_,hH,hJ⟩
  · change (if v.strongG then (row P).G else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho Lens.flight_thin b.gm b.gc
          (hz (F:=b.g) hc.limit hc.budget) Entry.G (sG hu) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.jet _ hp hn,sv.1 hu,?_⟩
            rw [hc.fg];exact cost.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.full hx (sho.tightBase s.located.lower src) here hj ht hG
    exact val_nn _
  · change (if v.strongH then (row P).H else 0) ≤
      value (if v = .front then (p.sheet.row j).J else (p.sheet.row j).H)
    split
    · next hu =>
        by_cases hfull : v = .full
        · rw [if_neg (show v ≠ .front by simp [hfull])]
          have src := single.tight sho (Lens.project_thin firstProjection) b.hm b.hc
            (hz (F:=b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.H (sH hfull) (by
              intro J hJ _
              have eJ : J = P := mem_singleton.mp hJ
              subst J
              refine ⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
              rw [hc.fh];exact cost.2.1)
          exact AtTick.single (p:=p.sheet) (j:=j) hc.strong hx (sho.tightLeft s.located.lower src) here hj ht hH'
        have hf : v = .front := by
          cases v <;> simp [Family.strongH] at hu hfull ⊢
        rw [if_pos hf]
        have cp : firstProjection.lens.Compatible (backMotion b.h) E :=
          ⟨b.hc.size,b.hc.heavy,b.hc.volume,b.hc.threshold,b.hc.staticCost⟩
        have src := single.tight (F:=backMotion b.h) sho (Lens.project_thin firstProjection) b.hm cp
          (hz (F:=backMotion b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.H (firstProjection.lens.rebate_free (by norm_num [backMotion])) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
            simpa only [backMotion,hc.fh] using cost.2.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.reverse hx (sho.tightLeft s.located.lower src) here hj ht hH'
    exact val_nn _
  · change (if v.strongJ then (row P).J else 0) ≤ _
    split
    · next hu =>
        have src := single.tight (F:=backMotion b.h) sho (Lens.project_thin secondProjection) b.hm right
          (hz (F:=backMotion b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.J (secondProjection.lens.rebate_free (by norm_num [backMotion])) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.second _ hp hn,sv.2.2 hu,?_⟩
            simpa only [backMotion,hc.fh] using cost.2.2)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.reverse hx (sho.tightRight s.located.lower src) here hj ht hJ'
    exact val_nn _
  · change (if v.useG then (row P).G else 0) ≤ _
    split
    · next hu =>
        by_cases safe : 2*(p.sheet.row j).C ≤ (p.sheet.row j).g
        · have hl := val_le.mpr safe
          rw [val_scale] at hl
          exact hG.trans hl
        have rebate := (wG hu).resolve_right (fun h => safe (h j hj))
        have src := single.tight sho Lens.flight_thin a.gm a.gc
          (hz (F:=a.g) rfl rfl) Entry.G rebate (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.jet _ hp hn,mv.1 hu,?_⟩
            rw [fg];exact cost.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.weak hx (sho.tightBase s.located.lower src) here hj ht hG
    exact val_nn _
  · change (if v.useH then (row P).H else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho (Lens.project_thin firstProjection) a.hm a.hc
          (hz (F:=a.h) (a.limits.trans rfl) (a.amount.trans rfl)) Entry.H (wH hu) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.first _ hp hn,mv.2 hu,?_⟩
            rw [fh];exact cost.2.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.half hx (sho.tightLeft s.located.lower src) here hj ht hH'
    exact val_nn _
end Iris71.Geo
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

def Geometry72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → OpenGroup (venue (band h m) i) r →
      ∃ v : Dual.Family, Eligible72 v P ∧ ParentCase (venue (band h m) i) (WithGrade r v) P

theorem shaped72 (f : Geometry72) : Shape72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  let pick := choose N C i plan.terms Δ cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have loc := s.sel.located
  have hq := quoted_at hk loc.row
  have reg := q.register ((panel h m).slope/1000) pick loc.gap
  have hc' : Correct plan.terms plan.strong :=
    ⟨plan.gates,plan.ratios.1,plan.ratios.2,plan.early⟩
  have hb := (plan.stamped i loc.row).onSheet loc.valid hc' plan.strongHOne
  obtain ⟨d,hc,hd⟩ := plan.bound
  have inv := q.invoices s.data s.count ⟨by have := s.low; omega,s.high⟩ hc _ plan.limit hd ((panel h m).slope/1000) pick
  have ok := plan.ordered i loc.row
  simp only [Docket.ok,Bool.and_eq_true] at ok
  have pay := expanded (p:=(book72 (band h m) i).parcel) s.sel.survey loc ok.1.1.1
  intro _ _ _ P hp _ hn ho
  obtain ⟨v,hv,hv'⟩ := f s cut sel P hp hn ho
  refine ⟨v,hv.1,hv',?_⟩
  have hm := q.measured (D:=plan.terms) s.sel s.count hq.stop hq.ceiling hp s.service
  exact reg.tick hp hn s.sel hb pay inv plan.gates plan.ratios.1 plan.ratios.2 hv ho hm.low
    (fun _ => baseProjection.rebate_free (by rw [plan.strongGOne];norm_num))
    (fun _ => firstProjection.lens.rebate_free (by rw [plan.strongHOne];norm_num))
    (fun _ => Or.inl (baseProjection.rebate_free (by rw [plan.weakGOne];norm_num)))
    (fun _ => firstProjection.lens.rebate_free (by rw [plan.weakHOne];norm_num))

end Atlas71.Physical.Mixed.Numeric
end

end

section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

theorem motion72 : MotionGrades72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  let pick := choose N C i plan.terms Δ cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have loc := s.sel.located
  have hq := quoted_at hk loc.row
  have reg := q.register ((panel h m).slope/1000) pick loc.gap
  have hc' : Correct plan.terms plan.strong :=
    ⟨plan.gates,plan.ratios.1,plan.ratios.2,plan.early⟩
  have hb := (plan.stamped i loc.row).onSheet loc.valid hc' plan.strongHOne
  obtain ⟨d,hc,hd⟩ := plan.bound
  have inv := q.invoices s.data s.count ⟨by have := s.low; omega,s.high⟩ hc _ plan.limit hd ((panel h m).slope/1000) pick
  have ok := plan.ordered i loc.row
  simp only [Docket.ok,Bool.and_eq_true] at ok
  have pay := expanded (p:=(book72 (band h m) i).parcel) s.sel.survey loc ok.1.1.1
  intro _ _ _ P hp _ hn ho
  intro v hv hback
  have hm := q.measured (D:=plan.terms) s.sel s.count hq.stop hq.ceiling hp s.service
  exact reg.tick hp hn s.sel hb pay inv plan.gates plan.ratios.1 plan.ratios.2 ⟨hv,hback⟩ ho hm.low
    (fun _ => baseProjection.rebate_free (by rw [plan.strongGOne];norm_num))
    (fun _ => firstProjection.lens.rebate_free (by rw [plan.strongHOne];norm_num))
    (fun _ => Or.inl (baseProjection.rebate_free (by rw [plan.weakGOne];norm_num)))
    (fun _ => firstProjection.lens.rebate_free (by rw [plan.weakHOne];norm_num))

end Atlas71.Physical.Mixed.Numeric
end

section
set_option maxHeartbeats 9600000
set_option maxRecDepth 43000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
namespace Edge72

def tree : ℕ → ℕ → Bounds
  | 0 => forest0
  | 1 => forest1
  | 2 => forest2
  | 3 => forest3
  | _ => forest4

def Pass (k : ℕ) (b : QuotePanel) : Prop :=
  Checks b.sheet.law.tax ∧ 8400 ≤ b.sheet.law.tax.proper ∧ 157 ≤ b.sheet.law.tax.curve ∧
  (k = 4 → (b.sheet.row b.sheet.n).C ≤ 207*unit ∧ (b.sheet.row b.sheet.n).G ≤ 75*unit ∧
    (b.sheet.row b.sheet.n).J ≤ 64*unit)
instance (k : ℕ) (b : QuotePanel) : Decidable (Pass k b) := by unfold Pass;infer_instance

def Aligned (k : ℕ) (b : QuotePanel) := b.sheet.book = tree k ∧ Pass k b
theorem nextEdge {k : ℕ} {l : List Bin} {i : Bin}
    (h : Aligned k (venue k i))
    (next : ∀ j ∈ l, Aligned k (venue k j)) :
    ∀ j ∈ i::l, Aligned k (venue k j) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact h
  exact next j u
theorem edgeBand0 : ∀ i ∈ Settlement.lane 0, Aligned 0 (venue 0 i) :=
  fun _ h => by simp [Settlement.lane] at h
theorem edgeBand1 : ∀ i ∈ Settlement.lane 1, Aligned 1 (venue 1 i) :=
  nextEdge (i:=b1_0) (show Aligned 1 panel67 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_1) (show Aligned 1 panel93 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_2) (show Aligned 1 panel16 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_3) (show Aligned 1 panel42 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_4) (show Aligned 1 panel68 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_5) (show Aligned 1 panel94 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_6) (show Aligned 1 panel17 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_7) (show Aligned 1 panel43 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_8) (show Aligned 1 panel69 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_9) (show Aligned 1 panel95 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_10) (show Aligned 1 panel18 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_11) (show Aligned 1 panel44 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_12) (show Aligned 1 panel70 from ⟨rfl,by decide +kernel⟩) <|
  (by simp)
theorem edgeBand2 : ∀ i ∈ Settlement.lane 2, Aligned 2 (venue 2 i) :=
  nextEdge (i:=b2_0) (show Aligned 2 panel96 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_1) (show Aligned 2 panel19 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_2) (show Aligned 2 panel45 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_3) (show Aligned 2 panel71 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_4) (show Aligned 2 panel97 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_5) (show Aligned 2 panel20 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_6) (show Aligned 2 panel46 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_7) (show Aligned 2 panel72 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_8) (show Aligned 2 panel98 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_9) (show Aligned 2 panel21 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_10) (show Aligned 2 panel47 from ⟨rfl,by decide +kernel⟩) <|
  (by simp)
theorem edgeBand3 : ∀ i ∈ Settlement.lane 3, Aligned 3 (venue 3 i) :=
  nextEdge (i:=b3_0) (show Aligned 3 panel73 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_1) (show Aligned 3 panel99 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_2) (show Aligned 3 panel22 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_3) (show Aligned 3 panel48 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_4) (show Aligned 3 panel74 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_5) (show Aligned 3 panel100 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_6) (show Aligned 3 panel23 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_7) (show Aligned 3 panel49 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_8) (show Aligned 3 panel75 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_9) (show Aligned 3 panel101 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_10) (show Aligned 3 panel24 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_11) (show Aligned 3 panel50 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_12) (show Aligned 3 panel76 from ⟨rfl,by decide +kernel⟩) <|
  (by simp)
theorem edgeBand4 : ∀ i ∈ Settlement.lane 4, Aligned 4 (venue 4 i) :=
  nextEdge (i:=b4_0) (show Aligned 4 panel102 from ⟨rfl,by decide +kernel⟩) <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem edgeAt {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ Settlement.lane k) :
    Aligned k (venue k i) := by
  interval_cases k
  · exact edgeBand0 i hi
  · exact edgeBand1 i hi
  · exact edgeBand2 i hi
  · exact edgeBand3 i hi
  · exact edgeBand4 i hi
end Edge72
end Iris71.Certificate.Corridor.Auction
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
open MvPolynomial
theorem seed_positive (p : PlaneLaw P F d) (v : InGraph P F H) (l : TwoLight P)
    (hy : 1 ≤ planeY F) : 1 ≤ planeA F ∧ 1 ≤ planeB F := by
  obtain ⟨G,u⟩ := make_law p v hy
  have hn : tangent F (jetH H) ∉ P := axis_det l v
  have h₃ : degreeOf 3 (jetH H) ≤ planeA F := by
    rw [u.shift]
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
    · rw [degreeOf_X_of_ne (by decide : (3:Fin 5) ≠ 2),add_zero]
      exact degreeOf_le_iff.mpr fun e he => (u.balance.bottom _ he).2.2.1
    exact degreeOf_le_iff.mpr fun e he => (u.balance.top _ he).2.2.1
  have h₄ : degreeOf 4 (jetH H) ≤ planeB F := by
    rw [u.shift]
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
    · rw [degreeOf_X_of_ne (by decide : (4:Fin 5) ≠ 2),add_zero]
      exact degreeOf_le_iff.mpr fun e he => (u.balance.bottom _ he).2.2.2
    exact degreeOf_le_iff.mpr fun e he => (u.balance.top _ he).2.2.2
  rw [tangent_apply] at hn
  constructor
  · by_contra! ha
    apply hn
    rw [pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 F = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)),
      pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 (jetH H) = 0 by omega),
      zero_mul,mul_zero,sub_zero]
    exact P.zero_mem
  by_contra! hb
  apply hn
  rw [pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 F = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)),
    pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 (jetH H) = 0 by omega),
    zero_mul,mul_zero,sub_zero]
  exact P.zero_mem
end Radial
end Iris71.Geo
end
end


noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual

def desk : ℕ → Panel
  | 0 => desk0
  | 1 => desk1
  | 2 => desk2
  | 3 => desk3
  | _ => desk4

def factor72 : ℕ → ℕ
  | 0 => 15959
  | 1 => 16374
  | 2 => 17555
  | 3 => 16095
  | _ => 10751

theorem prices {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ Settlement.lane k) :
    (desk k).ok (venue k i).sheet.book (factor72 k) = true := by
  rw [(Edge72.edgeAt hk hi).1]
  interval_cases k
  · exact voted0
  · exact voted1
  · exact voted2
  · exact voted3
  · exact voted4
end Iris71.Certificate.Corridor.Auction.Port

namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ} {b : QuotePanel}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}

def Physical72 (b : QuotePanel) (P : Ideal R) (r : Entry) :=
  ∀ {F d}, PlaneLaw P F d → 1 ≤ planeY F → ∀ {a : Bounds},
    Plane.fee θ (planeX F) (planeY F)/θ+1 ≤ a.tick →
    val a.z*r.N ≤ Lines.B*Plane.fee θ (planeX F) (planeY F) →
    b.sheet.law.AxisPaid a r

theorem Fence72.floors (a : Fence72 r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) :
    floorG E (planeX F) (planeY F) ≤ r.G ∧
    Port.height E (planeX F) (planeY F) (planeB F) Lines.B ≤ r.H ∧
    Port.height E (planeX F) (planeY F) (planeA F) Lines.A ≤ r.J := by
  have he : 0 ≤ E := by linarith only [a.size]
  have hg : floorG E (planeX F) (planeY F) ≤ r.G :=
    (mul_le_mul_of_nonneg_left (p.fee_le a.par.size) he).trans a.degree.ge
  have h₁ : 2*Plane.a θ*(planeB F:ℚ) ≤ degreeI P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerI a.par.prime a.par.size hv)
  have h₂ : 2*Plane.a θ*(planeA F:ℚ) ≤ degreeJ P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerJ a.par.prime a.par.size hv)
  refine ⟨hg,?_,?_⟩
  · have hh := (mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
    norm_num [Port.height,Lines.B] at hh ⊢
    linarith only [hg,hh]
  have hh := (mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
  norm_num [Port.height,Lines.A] at hh ⊢
  linarith only [hg,hh]

theorem Fence72.voted (a : Fence72 r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F ≤ 2 → 4 ≤ planeX F) (hb : 1 ≤ planeB F)
    (pay : Physical72 b P r)
    (chosen : Port.Covered b.sheet.book E (planeX F) (planeY F) (planeA F) (planeB F) r.N) :
    Live72.Outlet72 b P r := by
  obtain ⟨k,i,hk,ht,path,bid⟩ := chosen
  obtain ⟨hG,hH,hJ⟩ := a.floors hv p
  refine ⟨Radial.family (planeX F) (planeY F) (planeB F),?_,?_,ParentCase.axis hk ht path
    ⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
      bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩⟩
  · unfold Radial.family
    split
    · exact p.full (by omega)
    split
    · exact ⟨F,d,p,hy,by omega,hb⟩
    split
    · exact p.front hy (by omega)
    trivial
  · unfold Radial.family;split_ifs <;> simp
  intro hz
  have h := bid.paid.resolve_left hz
  exact pay p hy h.1 h.2
end Iris71.Certificate.Corridor.Section
end

end
end PackRibbonJoint

section PackPeakParent7114
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}



open Iris71.Certificate.Interval Iris71.Dual Live72
variable {R₀ : Entry} {v : Family} {c : Peak.Concert}
theorem peak_gates : Gates72 billPeak := ⟨rfl,rfl⟩

theorem peak_book {m : Peak.Manifest} {p : Auction.Sheet}
    (ok : Peak.Stamped m i p) (hi : i.check = true) :
    TickBook 11431922 i p billPeak strongPeak m.widths := by
  have hz : dJPeak.Valid (backMotion strongPeak.h) 100000000
      (secondProjection.lens.cutoff (backMotion strongPeak.h)) := by
    have eq : backMotion strongPeak.h = mJPeak := rfl
    rw [eq]
    have hc : secondProjection.lens.cutoff mJPeak = 109/100 := by
      norm_num [Lens.cutoff,Projection.lens,topRate,mJPeak]
    rw [hc]
    exact okJPeak
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,
    Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic strongPeak.gv ok.strong,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic strongPeak.hv ok.high,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic hz ok.reverse,
    Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic billPeak.gv ok.base,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic billPeak.hv ok.front,?_⟩
  intro tab pool w t hx source n hn
  exact ok.boundary hx source (Bool.and_eq_true_iff.mp (Iris71.Certificate.allN_eq.mp ok.ticks n (Nat.lt_succ_of_le hn))).1

theorem admitPeak (hv : Admissible72 v P) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) : AdmitGrade billPeak P (WithGrade R₀ v) := by
  have hf := o.2.2.1
  norm_num [Dual.val,Dual.unit,rat] at hf
  obtain ⟨hg,hh⟩ := hv.directions peak_gates
  constructor
  · unfold Entry.g
    split
    · next h₀ =>
        intro _
        refine ⟨hg h₀,?_⟩
        change 3/100*R₀.G ≤ R₀.N
        linarith only [hf,h.low]
    exact fun h₀ => (h₀ rfl).elim
  unfold Entry.h
  split
  · next h₀ =>
      intro _
      refine ⟨hh h₀,?_⟩
      change 303/10000*R₀.H ≤ R₀.N
      linarith only [hf,h.height]
  exact fun h₀ => (h₀ rfl).elim

theorem fifthScreen (hv : Admissible72 v P) (h : v.useG = true) :
    baseProjection.Screen mZPeak P ∧ Weak.ZSite baseProjection mZPeak P := by
  obtain ⟨F,d,p,y⟩ := (hv.directions peak_gates).1 h
  exact ⟨⟨F,d,p,le_trans (show mZPeak.Y ≤ billPeak.g.Y by norm_num [mZPeak,billPeak,mgPeak]) y⟩,
    Weak.ZSite.of_screen ⟨F,d,p,le_trans (show mZPeak.gain*mZPeak.Y ≤ billPeak.g.Y by
      norm_num [mZPeak,billPeak,mgPeak]) y⟩⟩

theorem baseSite (hv : Admissible72 v P)
    (hg : v = .weak → Weak.Site baseProjection billPeak.g P)
    (hr : (WithGrade R₀ v).g ≠ 0) : Weak.Site baseProjection billPeak.g P := by
  have h : v.useG = true := by
    by_contra hn
    exact hr (by simp [WithGrade,Entry.g,hn])
  cases v with
  | full =>
    change Iris71.Geo.Classified .full P at hv
    rcases hv with h|⟨F,d,p,hy⟩
    · contradiction
    exact Weak.Site.of_screen ⟨F,d,p,le_trans (show billPeak.g.gain*billPeak.g.Y ≤ topRate by
      norm_num [billPeak,mgPeak,topRate]) hy⟩
  | weak => exact hg rfl
  | _ => contradiction

theorem chooseRaw (hp : P ≠ ⊥) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) (ha : AdmitGrade billPeak P (WithGrade R₀ v))
    (hg : (WithGrade R₀ v).g ≠ 0 → Weak.Site baseProjection billPeak.g P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZPeak P ∧ Weak.ZSite baseProjection mZPeak P)
    (u : Peak.Classified c (WithGrade R₀ v) z) : ChoiceAt c P R₀ := by
  refine ⟨v,z,fun he => (hp he).elim,ha,hg,?_,?_,u⟩
  · intro hz
    obtain ⟨he,hs,hzsite⟩ := values hz
    refine ⟨hp,he,hs,?_,hzsite⟩
    change 3/100*z ≤ R₀.N
    have hf := o.2.2.1
    norm_num [Dual.val,Dual.unit,rat] at hf
    linarith only [he,hf,h.low]
  change z ≤ 2*R₀.H
  by_cases hz : z = 0
  · rw [hz];exact mul_nonneg (by norm_num) h.height
  linarith only [h.low,(values hz).1]

theorem chooseFrom (hp : P ≠ ⊥) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) (hv : Admissible72 v P)
    (hg : v = .weak → Weak.Site baseProjection billPeak.g P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZPeak P ∧ Weak.ZSite baseProjection mZPeak P)
    (u : Peak.Classified c (WithGrade R₀ v) z) : ChoiceAt c P R₀ :=
  chooseRaw hp o h (admitPeak hv o h) (baseSite hv hg) values u

def ordinaryPanel (c : Peak.Concert) : QuotePanel :=
  {c.panel with sheet := {c.core.sheet with book := fun x => {c.core.sheet.book x with fee := 0}}}

theorem noAxisCase (hp : P ≠ ⊥) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) (hv : Admissible72 v P) (ok : c.panel.well = true)
    (obs : Observed c.panel (WithGrade R₀ v))
    (it : Item (ordinaryPanel c) (WithGrade R₀ v)) :
    ChoiceAt c P R₀ := by
  cases it with
  | free ht => exact (o.2.1.ne ht).elim
  | small hs =>
    have hn : v ≠ .weak := by
      intro he
      subst v
      cases hs with
      | front hf _ => contradiction
      | back hf _ => contradiction
      | proper hf _ => rcases hf with hf|hf <;> contradiction
    exact chooseFrom hp o h hv (fun he => (hn he).elim) (fun h => (h rfl).elim) (Peak.small obs ok hs)
  | @curve k hk =>
    have route := Peak.profile obs ok hk
    by_cases he : k = 10
    · subst k
      have hv' : v = .weak := hk.kind.trans (show face 10 = .weak from rfl)
      subst v
      have hg : AdmitGrade billPeak P (WithGrade R₀ .front) := by
        exact ⟨fun h => (h rfl).elim,(admitPeak hv o h).2⟩
      change Peak.Classified c (WithGrade R₀ .front) R₀.G at route
      exact chooseRaw hp o h hg (fun h => (h rfl).elim)
        (fun _ => ⟨rfl,fifthScreen hv rfl⟩) route
    rw [Peak.ordinaryGrade.other he] at route
    have hn : v ≠ .weak := by
      have hk' : v = face k := hk.kind
      rw [hk']
      simp [face,he]
      split_ifs <;> simp
    apply chooseFrom hp o h hv (fun h => (hn h).elim) _ route
    intro hz
    split at hz
    · next hu =>
        rw [if_pos hu]
        refine ⟨rfl,fifthScreen hv ?_⟩
        change (WithGrade R₀ v).family.useG = true
        rw [hk.kind]
        unfold Peak.Uses at hu
        unfold face
        split_ifs <;> first | rfl | omega
    contradiction
  | axis hk hu path charge =>
      have hn : R₀.N ≤ Dual.val 0 := charge.limit
      have hp := (mul_nonneg (Dual.val_nn _) h.height).trans_lt o.2.2.1
      exact (hp.not_ge (hn.trans val_zero.le)).elim
end Iris71.Certificate.Corridor.Section
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}



open Iris71.Certificate.Interval Iris71.Dual

open Live72
theorem fullObservation {c : Peak.Concert} {v : Family} {u : Entry}
    (meas : Measured c.panel u) (side : val c.core.sheet.law.tax.s*u.Q ≤ u.H)
    (caps : AllGrades72 c.panel P u) (hv : Eligible72 v P) :
    Observed c.panel (WithGrade u v) :=
  ⟨meas.start,meas.stop,meas.count,meas.ceiling,meas.debit,meas.pay,side,meas.degree,
    meas.height,meas.other,meas.low,meas.half,meas.plain,caps v hv.1 hv.2⟩

theorem ordinaryPeak {tab : Layers (value 11431922)}
    (s : Selection N G C (15480/1000) tab 5135242 (bp0::peakLane) i j)
    (q : Regular N C i j g w₀ Γ Δ cut) (u : Ruling.Tuned.Agreement g w₀ Γ h)
    (hl : 1070 ≤ h) (hu : h ≤ 1208) (hn : 264940000000000000 = Γ.card)
    (hp : P ∈ sponsors N C i Δ cut) (hne : P ≠ ⊥) (axis : isAxis P = false)
    (o : OpenGroup (Peak.venue i).panel (postedRow N C i billPeak Δ cut P))
    (meas : Measured (Peak.venue i).panel (postedRow N C i billPeak Δ cut P))
    (live : Live72 g w₀ Γ (fiber Δ (home N C i cut) P) h P (postedRow N C i billPeak Δ cut P))
    (caps : AllGrades72 (Peak.venue i).panel P (postedRow N C i billPeak Δ cut P)) :
    ChoiceAt (Peak.venue i) P (postedRow N C i billPeak Δ cut P) := by
  let panel := ordinaryPanel (Peak.venue i)
  have terms := Peak.all_terms i s.located.row
  have prices := Peak.specs i s.located.row
  have tune := terms.tuning hl hu
  obtain ⟨v,hv,hb,cert⟩ := live.ordinaryRoute (b:=panel) axis hn (lids prices.2 o caps) prices.1 tune
  have pay := Peak.service (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
  have paid : Service g w₀ Γ N C i j (15480/1000) panel := ⟨pay.lines,pay.face⟩
  have hi := (Peak.all_ready i s.located.row).high.symm.trans_le terms.upper
  have it := q.peakItem (p:=panel) (D:=billPeak) (v:=v) s hp hne
    (Sheets.frame terms.frame) tune u hi (by decide) paid peak_limits live.right cert
  have ctr := q.control (D:=billPeak) s hp hne terms.frame.2.2.1
  exact noAxisCase hne o meas hv terms.ok (fullObservation meas ctr caps ⟨hv,hb⟩) it

end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
def Last (i : Bin) : Prop :=
  let b := (venue i).core.sheet
  (b.row b.n).C ≤ 1200*unit ∧ (b.row b.n).G ≤ 620*unit

private theorem added {i : Bin} {l : List Bin}
    (h : Last i) (t : ∀ j ∈ l, Last j) : ∀ j ∈ i::l, Last j := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

theorem last : ∀ i ∈ bp0 :: peakLane, Last i := by
  exact
    added (i:=bp0) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp1) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp2) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp3) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp4) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp5) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp6) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp7) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp8) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp9) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp10) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp11) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp12) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp13) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp14) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp15) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp16) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp17) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp18) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp19) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp20) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp21) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp22) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp23) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp24) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp25) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp26) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp27) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp28) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp29) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp30) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp31) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp32) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp33) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp34) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp35) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp36) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp37) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp38) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp39) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp40) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp41) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp42) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp43) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp44) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp45) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp46) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp47) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp48) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp49) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp50) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp51) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp52) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp53) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp54) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp55) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp56) (by unfold Last;dsimp only;decide +kernel) <|
    fun _ h => by simp at h
end Iris71.Certificate.Corridor.Auction.Peak

namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
def PeakAxes : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1070 ≤ h → h ≤ 1208 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11431922)} {i j : Bin},
    Selection N (c*15480) (c*1000) (15480/1000) tab 5135242 (bp0::peakLane) i j →
    (Settlement.mkFrame 11431922 15480 i j).safe (Settlement.peakCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → ∀ P ∈ sponsors N (c*1000) i (keepOnly N (c*1000) i t cut) cut, P ≠ ⊥ →
      let a := postedRow N (c*1000) i Iris71.Certificate.Interval.billPeak (keepOnly N (c*1000) i t cut) cut P
      OpenGroup (Peak.venue i).panel a → isAxis P = true →
      Measured (Peak.venue i).panel a →
      Live72 g w t (fiber (keepOnly N (c*1000) i t cut) (home N (c*1000) i cut) P) h P a →
      AllGrades72 (Peak.venue i).panel P a → ChoiceAt (Peak.venue i) P a




open Iris71.Certificate.Interval
theorem groups_of_axes (f : PeakAxes) : PeakGroups := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen P hp hne r o
  let C := c*1000
  let Δ := keepOnly N C i t cut
  let pick := choose N C i billPeak Δ cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
  have keep := chosen.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨chosen,ht,keep.sub,keep.ok⟩
  have ready := Peak.all_ready i s.located.row
  have reg := q.register (15480/1000) pick s.located.gap
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) mgPeak
    (by norm_num [mgPeak])
    (by norm_num [Ruling.Tuned.trimRate,Iris71.Dual.V,mgPeak,Settlement.scale])
    (15480/1000) pick
  have pay := Peak.service (g:=g) (w:=w) (t:=t) (h:=h) u (by omega) hu s
  have meas : Measured (Peak.venue i).panel r := q.measured (D:=billPeak) s hn ready.stop ready.high hp pay
  obtain ⟨d,ok⟩ := Peak.enrolled i s.located.row
  have tc := peak_book ok s.located.valid
  have coins := Peak.expandedPeak s.survey s.located ok.clock
  have caps : AllGrades72 (Peak.venue i).panel P r := by
    intro v hv hb
    have sH : v = .full → firstProjection.lens.Rebates strongPeak.h {P} id
        (fun J => (registerRow N C i (15480/1000) Δ cut pick J).H) := by
      intro heq
      have hhigh := o.2.2.1
      norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat] at hhigh
      apply q.full_rebate u (by omega) rfl (by norm_num [strongPeak,mHPeak])
        (by norm_num [strongPeak,mHPeak]) strongPeak.hc.volume (15480/1000) pick _ hp
      · change 303/10000 * r.H ≤ r.N
        linarith only [hhigh,meas.height]
      · subst v
        exact hv
    exact reg.tick hp hne s tc coins inv peak_gates rfl rfl ⟨hv,hb⟩ o meas.low
      (fun _ => baseProjection.rebate_free (by norm_num [strongPeak,mGPeak])) sH
      (fun _ => .inr (fun n hn => of_decide_eq_true
        (Bool.and_eq_true_iff.mp (Iris71.Certificate.allN_eq.mp ok.ticks n (Nat.lt_succ_of_le hn))).2))
      (fun _ => firstProjection.lens.rebate_free (by norm_num [billPeak,mhPeak]))
  have lastCap : r.H ≤ 1460 ∧ r.J ≤ 1460 := by
    have ht' := o.2.1.le.trans (Iris71.Dual.val_le.mpr (Peak.specs i s.located.row).2.1)
    obtain ⟨hc,_⟩ := Peak.last i s.located.row
    have v := caps .base trivial (by simp) _ le_rfl ht'
    have lim := (Iris71.Dual.val_le.mpr hc).trans
      (show Iris71.Dual.val (1200*Iris71.Dual.unit) ≤ 1460 by
        norm_num [Iris71.Dual.val,Iris71.Dual.unit,Iris71.Certificate.rat])
    exact ⟨v.2.2.2.2.2.1.trans lim,v.2.2.2.2.2.2.trans lim⟩
  have live := q.livePeak s peak_limits u ⟨by omega,by omega⟩ (by norm_num) hp hne o lastCap
  cases he : isAxis P with
  | false => exact ordinaryPeak s q u (by omega) hu hn hp hne he o meas live caps
  | true => exact f u hn hl hu hs hm h5 h6 lift s safe hits cut chosen P hp hne o he meas live caps
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ}

structure PeakFence (r : Entry) (P : Ideal R) (E : ℚ) : Prop where
  par : Parent P true
  size : 10751/1000 ≤ E
  degree : r.G = E*degreeG P
  front : E*degreeI P = 4*Lines.B*(r.H-r.G/2)
  back : E*degreeJ P = 4*Lines.A*(r.J-r.G/2)
  left : r.H ≤ 1200
  right : r.J ≤ 1200
  wide : 15480/1000 ≤ E
  full : Iris71.Geo.Classified .full P → r.G ≤ 620
  first : Iris71.Geo.Classified .front P → r.H ≤ 640
  second : Iris71.Geo.Classified .back P → r.J ≤ 640

namespace PeakFence
variable (a : PeakFence r P E)
include a

theorem bound (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) :
    AxisBounds P F ∧ planeA F ≤ 11000 ∧ planeB F ≤ 2000 ∧ degreeG P ≤ 185 := by
  have ha := height_axis p.pos (p.lowerJ a.par.prime a.par.size hv)
  have hb := height_axis p.pos (p.lowerI a.par.prime a.par.size hv)
  have hi : 0 ≤ degreeI P := by linarith only [hb,Nat.cast_nonneg (α:=ℚ) (planeB F)]
  have hj : 0 ≤ degreeJ P := by linarith only [ha,Nat.cast_nonneg (α:=ℚ) (planeA F)]
  have hg := p.one_le a.par.size hy
  have h₀ : 0 ≤ degreeG P := by linarith only [hg]
  have hd := a.degree
  have h₁ := a.front
  have h₂ := a.back
  norm_num [Lines.A,Lines.B] at h₁ h₂
  have hl : degreeG P ≤ 185 ∧ degreeI P ≤ 1270 ∧ degreeJ P ≤ 16480 := by
    have he := a.wide
    have hs := mul_le_mul_of_nonneg_right he h₀
    have ht := mul_le_mul_of_nonneg_right he hi
    have hu := mul_le_mul_of_nonneg_right he hj
    constructor
    · linarith only [ht,h₁,a.left,hd,hs,hi]
    constructor
    · linarith only [ht,h₁,a.left,hd,hs,h₀]
    linarith only [hu,h₂,a.right,hd,hs,h₀]
  have hm : (planeA F:ℚ) ≤ 11000 ∧ (planeA F:ℚ)*degreeG P ≤ 11800*93 := by
    by_cases h : 500 ≤ planeA F
    · have hx : (planeA F:ℚ) ≤ 11000 ∧ degreeG P ≤ 93 := by
        have he := a.wide
        have hs := mul_le_mul_of_nonneg_right he h₀
        have hu := mul_le_mul_of_nonneg_right he hj
        constructor <;> linarith only [hu,h₂,a.second (p.back h),hd,hs,h₀,hj,ha]
      exact ⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
    have hz : (planeA F:ℚ) ≤ 500 := by exact_mod_cast (show planeA F ≤ 500 by omega)
    exact ⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
  refine ⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
    by exact_mod_cast hm.1,?_,hl.1⟩
  by_cases h : 18 ≤ planeB F
  · have hs := mul_le_mul_of_nonneg_right a.size h₀
    have ht := mul_le_mul_of_nonneg_right a.size hi
    have hf := a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
    have hu : (planeB F:ℚ) ≤ 2000 := by linarith only [hb,hf,h₁,ht,hd,hs,h₀]
    exact_mod_cast hu
  omega

end PeakFence
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section.PeakFence
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {φ : Phase}

theorem proper (a : PeakFence r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (pk : Packet72 g w t h) (tc : Tuning72 φ h) (pr : φ.L ≤ 72936)
    (sub : Γ ⊆ t) (hon : On g w P Γ) (cnt : r.N*Census.scale ≤ Γ.card)
    (high : val 6000000*r.H < r.N) :
    (r.N ≤ val 8400*(r.H+35)*r.H) ∨
    ((Iris71.Geo.Classified .full P ∨ Iris71.Geo.Classified .front P) ∧
      ∀ x ≥ r.H, r.N ≤ val 157*(x+38)^2*r.H) := by
  obtain ⟨b,_,_,ht⟩ := a.bound hv p hy
  have hf := a.front
  norm_num [Lines.B] at hf
  have hg := a.degree
  have h₀ : 0 ≤ degreeG P := by linarith only [b.one]
  have h₁ := mul_le_mul_of_nonneg_right a.size h₀
  have h₂ := mul_le_mul_of_nonneg_right a.size b.front
  have hm : 10751/2000*degreeG P ≤ r.H := by linarith only [hf,hg,h₁,h₂,b.front]
  have he : degreeI P ≤ 1171/1000*(r.H-10751/2000*degreeG P) := by
    linarith only [hf,hg,h₁,h₂,b.front]
  have room' (h : 15480/1000 ≤ E) : AxisRoom (degreeG P) (degreeI P) r.H := by
    have hs := mul_le_mul_of_nonneg_right h h₀
    have hu := mul_le_mul_of_nonneg_right h b.front
    refine ⟨b.one,b.front,?_,?_⟩ <;> linarith only [hf,hg,hs,hu,h₀,b.front]
  have rd := axis_read_high a.par p hy (by by_cases hf : planeY F = 1 <;> [exact .inr (hx hf);omega])

  by_cases h : 2 ≤ planeY F ∨ 6 ≤ planeX F
  · have hc := p.full (h.imp_right fun u => Or.inl ⟨hy,u⟩)
    have hv' : degreeG P ≤ 42 := by
      linarith only [mul_le_mul_of_nonneg_right a.wide h₀,a.full hc,hg]
    have hfc := p.fee_le a.par.size
    have hy' := (Dual.slope.le_fee (by exact_mod_cast p.xy)).trans hfc
    have hx' : θ*(planeX F:ℚ) ≤ degreeG P+1 := by
      unfold Plane.fee at hfc
      linarith only [hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
    have hk : (degreeG P+1)/θ ≤ 90 ∨ (degreeG P+1)/θ ≤ 135 ∧ 20 ≤ degreeG P ∧ degreeG P ≤ 42 := by
      rw [θ]
      rcases le_total (degreeG P) 20 with ht|ht
      · left;linarith
      exact Or.inr ⟨by linarith only [hv'],ht,hv'⟩
    have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) hk)
    exact .inr ⟨.inl hc,fun _ h => (room' a.wide).large b.seedB hs h⟩
  have hx' : θ*(planeX F:ℚ) ≤ 2 := by
    unfold θ
    linarith only [show (planeX F:ℚ) ≤ 5 by exact_mod_cast (show planeX F ≤ 5 by omega)]
  have hy' : (planeY F:ℚ)+1 ≤ 2 := by rw [show planeY F = 1 by omega];norm_num
  have hk : 2/θ ≤ 90 := by norm_num [θ]
  by_cases hb : planeB F ≤ 18
  · exact .inl (axis_base b.one hm he (by exact_mod_cast hb)
      (cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_tall b.one ht) hx' hy' (Or.inl hk))))
  have hc := p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
  have hv' : degreeG P ≤ 82 := by
    have li : (18:ℚ) ≤ planeB F := by exact_mod_cast (show 18 ≤ planeB F by omega)
    linarith only [a.first hc,mul_le_mul_of_nonneg_right a.wide h₀,
      mul_le_mul_of_nonneg_right a.wide b.front,hg,hf,b.seedB,li]
  have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one hv') hx' hy' (Or.inl hk))
  exact .inr ⟨.inr hc,fun _ h => (room' a.wide).medium b.seedB hs h⟩
end Iris71.Certificate.Corridor.Section.PeakFence
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ} {b : QuotePanel}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}

theorem PeakFence.floors (a : PeakFence r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) :
    floorG E (planeX F) (planeY F) ≤ r.G ∧
    Port.height E (planeX F) (planeY F) (planeB F) Lines.B ≤ r.H ∧
    Port.height E (planeX F) (planeY F) (planeA F) Lines.A ≤ r.J := by
  have he : 0 ≤ E := by linarith only [a.size]
  have hg : floorG E (planeX F) (planeY F) ≤ r.G :=
    (mul_le_mul_of_nonneg_left (p.fee_le a.par.size) he).trans a.degree.ge
  have h₁ : 2*Plane.a θ*(planeB F:ℚ) ≤ degreeI P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerI a.par.prime a.par.size hv)
  have h₂ : 2*Plane.a θ*(planeA F:ℚ) ≤ degreeJ P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerJ a.par.prime a.par.size hv)
  refine ⟨hg,?_,?_⟩
  · have hh := (mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
    norm_num [Port.height,Lines.B] at hh ⊢
    linarith only [hg,hh]
  have hh := (mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
  norm_num [Port.height,Lines.A] at hh ⊢
  linarith only [hg,hh]

end Iris71.Certificate.Corridor.Section
end

end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {P : Ideal R} {F : R} {d : ℕ} {E : ℚ} {g : Decoders} {w : K} {t : Finset K}
variable {e : Entry} {c : Children N C i j} {a : Bounds}

theorem Batch.payPeak (u : Batch c g w t E e) (s : Selection N G C E L f (bp0::peakLane) i j)
    (frame : Sheets.Frame p.sheet.law.phase E) (tune : Tuning72 p.sheet.law.phase h)
    (pk : Packet72 g w t h) (ht : i.hi ≤ 8420) (hM : 5411000 ≤ M)
    (srv : Service g w t N C i j E p)
    (hc : Edge72.Checks p.sheet.law.tax) (he : 0 ≤ e.N)
    (through : ∀ J ∈ u.nodes, P ≤ J) (pl : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hq : Plane.fee θ (planeX F) (planeY F)/θ+1 ≤ a.tick)
    (hx : val a.z*e.N ≤ Lines.B*Plane.fee θ (planeX F) (planeY F)) :
    p.sheet.law.AxisPaid a e := by
  apply u.axisPay srv he
  intro J hj hd r hr m hm hm' z hz
  have π := u.peakPanel s frame tune pk ht hM hj hd hr.1
  have hvalid := c.valid J (u.some hj)
  rw [hd] at hvalid
  have hp : Surface J := (hvalid.resolve_left (by simp)).2
  have cart := Sheets.cartesian (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk tune frame
    (u.subset J hj) (u.onCurve J hj)
  have h₀ := π.reads pl.prime (through J hj pl.mem) pl.free hy
  let B := surfaceSheet J π.size.le (u.fibre J).card
  have hq' := Edge72.sheet (z:=min e.N B.N) h₀ frame cart hr (by exact_mod_cast pl.xy)
    (by exact_mod_cast hy) (surfaceN_nn (projected_dimension π.prime π.size π.seeds true).le)
    (projected_N π.prime π.size π.seeds true) rfl hq (min_le_right _ _) (le_min he B.samples)
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) (val_nn a.z)).trans hx) hc hm hm' hz
  unfold Sheets.Card.q at hq'
  unfold Children.samples Children.loss Children.pay
  rw [hd,if_pos rfl,u.time J hj]
  change _ ≤ (e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/Sheets.norm E)
  rw [←mul_div_assoc]
  exact hq'

namespace Peak
private theorem more {i : Bin} {l : List Bin}
    (h : Edge72.Pass 0 (venue i).panel) (t : ∀ j ∈ l, Edge72.Pass 0 (venue j).panel) :
    ∀ j ∈ i::l, Edge72.Pass 0 (venue j).panel := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

set_option maxHeartbeats 36000000 in
theorem physical : ∀ i ∈ bp0 :: peakLane, Edge72.Pass 0 (venue i).panel := by
  exact
    more (i:=bp0) (by decide +kernel) <|
    more (i:=bp1) (by decide +kernel) <|
    more (i:=bp2) (by decide +kernel) <|
    more (i:=bp3) (by decide +kernel) <|
    more (i:=bp4) (by decide +kernel) <|
    more (i:=bp5) (by decide +kernel) <|
    more (i:=bp6) (by decide +kernel) <|
    more (i:=bp7) (by decide +kernel) <|
    more (i:=bp8) (by decide +kernel) <|
    more (i:=bp9) (by decide +kernel) <|
    more (i:=bp10) (by decide +kernel) <|
    more (i:=bp11) (by decide +kernel) <|
    more (i:=bp12) (by decide +kernel) <|
    more (i:=bp13) (by decide +kernel) <|
    more (i:=bp14) (by decide +kernel) <|
    more (i:=bp15) (by decide +kernel) <|
    more (i:=bp16) (by decide +kernel) <|
    more (i:=bp17) (by decide +kernel) <|
    more (i:=bp18) (by decide +kernel) <|
    more (i:=bp19) (by decide +kernel) <|
    more (i:=bp20) (by decide +kernel) <|
    more (i:=bp21) (by decide +kernel) <|
    more (i:=bp22) (by decide +kernel) <|
    more (i:=bp23) (by decide +kernel) <|
    more (i:=bp24) (by decide +kernel) <|
    more (i:=bp25) (by decide +kernel) <|
    more (i:=bp26) (by decide +kernel) <|
    more (i:=bp27) (by decide +kernel) <|
    more (i:=bp28) (by decide +kernel) <|
    more (i:=bp29) (by decide +kernel) <|
    more (i:=bp30) (by decide +kernel) <|
    more (i:=bp31) (by decide +kernel) <|
    more (i:=bp32) (by decide +kernel) <|
    more (i:=bp33) (by decide +kernel) <|
    more (i:=bp34) (by decide +kernel) <|
    more (i:=bp35) (by decide +kernel) <|
    more (i:=bp36) (by decide +kernel) <|
    more (i:=bp37) (by decide +kernel) <|
    more (i:=bp38) (by decide +kernel) <|
    more (i:=bp39) (by decide +kernel) <|
    more (i:=bp40) (by decide +kernel) <|
    more (i:=bp41) (by decide +kernel) <|
    more (i:=bp42) (by decide +kernel) <|
    more (i:=bp43) (by decide +kernel) <|
    more (i:=bp44) (by decide +kernel) <|
    more (i:=bp45) (by decide +kernel) <|
    more (i:=bp46) (by decide +kernel) <|
    more (i:=bp47) (by decide +kernel) <|
    more (i:=bp48) (by decide +kernel) <|
    more (i:=bp49) (by decide +kernel) <|
    more (i:=bp50) (by decide +kernel) <|
    more (i:=bp51) (by decide +kernel) <|
    more (i:=bp52) (by decide +kernel) <|
    more (i:=bp53) (by decide +kernel) <|
    more (i:=bp54) (by decide +kernel) <|
    more (i:=bp55) (by decide +kernel) <|
    more (i:=bp56) (by decide +kernel) <|
    fun _ h => by simp at h
end Peak
end Iris71.Certificate.Corridor.Auction
end
end
end PackPeakParent7114
