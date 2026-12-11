import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k_V4
set_option autoImplicit false
set_option Elab.async false

namespace Koala6978.Jet4.Subcase2bSound24k_V4
open Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k Koala6978.Jet4.Subcase2bSound24k_V2 Koala6978.Jet4.Subcase2bSound24k_Alpha
def checkBC8Direct (t34Top32 : ℕ → ℕ) (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ)
    (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ) (a : Alpha14) (ft : FarkasTab)
    (r dim2 card2 B2b B2j B2t W_r_need : ℕ) : ℕ → BC8RecFn :=
  Nat.rec (motive := fun _ => BC8RecFn)
    (fun _ _ _ _ _ _ _ _ _ => none)
    (fun _ next s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi bytes =>
      match bytes with
      | [] => none
      | op :: rest =>
        bif Nat.ble 64 op then
          bif Nat.ble op 120 then bc8LeafHigh t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
          else bif Nat.ble 124 op then bc8LeafHigh t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
          else checkBC8_sp next s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
        else bif Nat.ble 16 op then
          checkBC8_trim b_lo j_lo t_lo W_lo MA_u ex_num wG0 a r next s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
        else bif nlt op 8 then
          checkBC8_lo0 dim2 card2 B2b B2j B2t next s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest
        else
          checkBC8_lo8 b_lo j_lo t_lo W_lo MA_u ex_num wG0 a r dim2 card2 B2b B2j B2t next s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi op rest)
theorem checkBC8Direct_eq (t34Top32 : ℕ → ℕ) (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ)
    (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ) (a : Alpha14) (ft : FarkasTab)
    (r dim2 card2 B2b B2j B2t W_r_need : ℕ) (n : ℕ) :
    checkBC8Direct t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need n = checkBC8 t34Top32 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N a ft r dim2 card2 B2b B2j B2t W_r_need n := by
  induction n with
  | zero =>
    funext a b c d e f g h bs
    rfl
  | succ n ih =>
    funext a b c d e f g h bs
    cases bs with
    | nil => rfl
    | cons h0 t =>
      simp only [checkBC8Direct, checkBC8] at *
      rw [ih]
end Koala6978.Jet4.Subcase2bSound24k_V4
