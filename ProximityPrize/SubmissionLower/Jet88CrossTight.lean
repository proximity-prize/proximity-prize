import ProximityPrize.SubmissionLower.Jet88Tight

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F]

theorem tightCross {G H : Word F} {r s w g v z y u : ℕ} (p : Prime G) (nh : ¬ G ∣ H)
    (bG : G ∈ box F 1 (r+1) s) (h0 : H.weightedTotalDegree wz = w)
    (hg : H.weightedTotalDegree joint = g) (hv : H.weightedTotalDegree wu = v)
    (zn : 1+w ≤ z) (yn : r+1+g ≤ y) (un : s+v ≤ u) :
    Module.finrank F (chunk (cut G H) z y u) + size (z-1) (y-(r+1)) (u-s) +
      size (z-w) (y-g) (u-v) ≤ size z y u + size (z-1-w) (y-(r+1)-g) (u-s-v) := by
  have hn : H ≠ 0 := fun e => nh (by rw [e]; exact dvd_zero _)
  let A := box F (z-1) (y-(r+1)) (u-s)
  let B := box F (z-w) (y-g) (u-v)
  let C := box F (z-1-w) (y-(r+1)-g) (u-s-v)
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
        rw [Nat.add_sub_cancel' (by omega : 1≤z), Nat.add_sub_cancel' (by omega : r+1≤y),
          Nat.add_sub_cancel' (by omega : s≤u)] at e
        exact e
      refine ⟨⟨G * q.val, mG⟩, ?_, rfl⟩
      apply LinearMap.mem_ker.mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_left : Ideal.span {G} ≤ cut G H) (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
    · rintro _ ⟨q, rfl⟩
      have mH : H * (q : Word F) ∈ W := by
        have bH : H ∈ box F w g v := mem_box.mpr ⟨h0.le,hg.le,hv.le⟩
        have e := box_mul bH q.2
        rw [Nat.add_sub_cancel' (by omega : w≤z), Nat.add_sub_cancel' (by omega : g≤y),
          Nat.add_sub_cancel' (by omega : v≤u)] at e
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
      rw [qa, weightedTotalDegree_mul wz H c hn cz, weightedTotalDegree_mul joint H c hn cz,
        weightedTotalDegree_mul wu H c hn cz, h0, hg, hv] at b
      exact mem_box.mpr ⟨by omega,by omega,by omega⟩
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

end Research6969.Jet88



