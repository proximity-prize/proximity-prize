import ProximityPrize.SubmissionLower.DdA3
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace Koala6978.ScalarRecover
noncomputable section
open i4 PolynomialDifferential Polynomial Finset

abbrev L : ℕ := 117000
abbrev spare : ℕ := 14072
abbrev τ : ℕ := 234000
abbrev Sample (S : Finset Node) := (Fin L → nU) × (S → nU)

def code (S : Finset Node) : degreeLT nU k →ₗ[nU] Sample S where
  toFun p := (fun j => (taylor center p.val).coeff j.val,
              fun i => p.val.eval (embed (node i.val)))
  map_add' p q := by
    apply Prod.ext <;> funext i <;> simp
  map_smul' c p := by
    apply Prod.ext <;> funext i <;> simp [eval_smul]

private theorem node_ne (x : K) : embed x - center ≠ 0 := by
  apply sub_ne_zero.mpr
  change apQ.RG (C x) ≠ apQ.RG Polynomial.X
  exact fun he => X_ne_C x (apQ.bch he).symm

theorem unique (S : Finset Node) (hs : S.card = spare) :
    Function.Injective (code S) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  have ht : Polynomial.X^L ∣ taylor center p.val := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    exact congrFun (congrArg Prod.fst hp) ⟨d,hd⟩
  obtain ⟨Q,hQ⟩ := ht
  apply Subtype.ext
  change p.val = 0
  by_contra h
  have hn : Q ≠ 0 := by
    intro hz
    apply h
    apply taylor_injective center
    rw [hQ,hz,mul_zero,map_zero]
  have hi : Function.Injective (fun i : Node => embed (node i) - center) :=
    fun _ _ he => node.injective (embed.injective (sub_left_inj.mp he))
  have hcard : S.card ≤ Q.natDegree := by
    classical
    apply gR.kL.agd _ hi Q hn
    intro i hsi
    have hv : (taylor center p.val).eval (embed (node i) - center) = 0 := by
      rw [taylor_apply,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel]
      exact congrFun (congrArg Prod.snd hp) ⟨i,hsi⟩
    rw [hQ,eval_mul,eval_pow,eval_X] at hv
    exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (node_ne _))
  have hd : (taylor center p.val).natDegree < k := by
    rw [natDegree_taylor]
    exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp p.property)
  rw [hQ,natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at hd
  exact (not_le_of_gt hd) ((Nat.add_le_add_left hcard L).trans' (by rw [hs]; decide))

def recover (S : Finset Node) (hs : S.card = spare) : degreeLT nU k ≃ₗ[nU] Sample S :=
  LinearEquiv.ofInjectiveOfFinrankEq (code S) (unique S hs) (by
    rw [(degreeLTEquiv nU k).finrank_eq,Module.finrank_prod,Module.finrank_pi,
        Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin,
        Fintype.card_coe,hs]
    decide)

theorem read_taylor (S : Finset Node) (hs : S.card = spare) (v : Sample S) (i : Fin L) :
    (taylor center ((recover S hs).symm v).val).coeff i.val = v.1 i :=
  congrFun (congrArg Prod.fst ((recover S hs).apply_symm_apply v)) i

def decode (S : Finset Node) (hs : S.card = spare) :
    Sample S →ₗ[nU] (Fin k → nU) :=
  ((recover S hs).symm.trans (degreeLTEquiv nU k)).toLinearMap

def unitV {S : Finset Node} (j : Fin L) : Sample S := (Pi.single j 1,0)

theorem decompose {S : Finset Node} (y : Fin L → nU) (w : S → nU) :
    (y,w) = (0,w) + ∑ j, y j • (unitV (S:=S) j) := by
  apply Prod.ext <;> funext i <;> simp [unitV,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

theorem decode_eq (S : Finset Node) (hs : S.card = spare)
    (y : Fin L → nU) (w : S → nU) (i : Fin k) :
    decode S hs (y,w) i = decode S hs (0,w) i + ∑ j, y j * decode S hs (unitV j) i := by
  rw [decompose y w,map_add,map_sum]
  simp only [map_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem embed_decode (S : Finset Node) (hs : S.card = spare)
    (w : Node → K) (f : Polynomial K) (hf : f.degree < k)
    (hw : ∀ i ∈ S, f.eval (node i) = w i) :
    decode S hs (fun j => (taylor center (f.map embed)).coeff j.val,
                 fun i => embed (w i.val)) = Gp f := by
  have hd : (f.map embed).degree < k := by
    rw [Polynomial.degree_map_eq_of_injective embed.injective]
    exact hf
  let p : degreeLT nU k := ⟨f.map embed,mem_degreeLT.mpr hd⟩
  have he : (fun j : Fin L => (taylor center (f.map embed)).coeff j.val,
                 fun i : S => embed (w i.val)) = recover S hs p := by
    apply Prod.ext
    · rfl
    · funext i
      change embed (w i.val) = (f.map embed).eval (embed (node i.val))
      rw [eval_map_apply,hw _ i.property]
  rw [he]
  change degreeLTEquiv nU k ((recover S hs).symm (recover S hs p)) = _
  rw [LinearEquiv.symm_apply_apply]
  funext i
  change (f.map embed).coeff i.val = _
  rw [coeff_map]
  rfl
end
end Koala6978.ScalarRecover
