import ProximityPrize.SubmissionLower.Rescue739Pure05
import ProximityPrize.SubmissionLower.Rescue739Pure06
import ProximityPrize.SubmissionLower.Rescue739Pure07

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Koala6978.Jet4.Subcase2bSound24k_V2
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCertBase
open Koala6978.Jet4.Subcase2bCertBase24k

def tailCapSumBlk (MA_u W_lo B J T n : ℕ) : ℕ :=
  if n == 0 then 0
  else
    let W_h := B + 5 * J + 9 * T
    let j_flat := min n (if W_lo == 0 then 0 else (2 * W_h) / W_lo)
    let acc0 := j_flat * MA_u
    let span := n - j_flat
    if span == 0 then acc0
    else
      let b1 := j_flat + span / 8
      let b2 := j_flat + (2 * span) / 8
      let b3 := j_flat + (3 * span) / 8
      let b4 := j_flat + (4 * span) / 8
      let b5 := j_flat + (5 * span) / 8
      let b6 := j_flat + (6 * span) / 8
      let b7 := j_flat + (7 * span) / 8
      acc0
        + (b1 - j_flat) * tailCapU MA_u B J T (j_flat + 1)
        + (b2 - b1) * tailCapU MA_u B J T (b1 + 1)
        + (b3 - b2) * tailCapU MA_u B J T (b2 + 1)
        + (b4 - b3) * tailCapU MA_u B J T (b3 + 1)
        + (b5 - b4) * tailCapU MA_u B J T (b4 + 1)
        + (b6 - b5) * tailCapU MA_u B J T (b5 + 1)
        + (b7 - b6) * tailCapU MA_u B J T (b6 + 1)
        + (n - b7) * tailCapU MA_u B J T (b7 + 1)

def canFitE0Loop24k (b_lo j_lo t_lo W_lo MA_u MA1920 ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (B J T s_lo r_max : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e0 =>
    let rb := B - e0 * b_lo
    let rj := J - e0 * j_lo
    let rt := T - e0 * t_lo
    let sub := 4 * e0 * (EX_DEN + ex_num)
    let hit :=
      if s_lo * EX_DEN ≤ sub then true
      else if rj == 0 then false
      else
        let rem4E := s_lo * EX_DEN - sub
        if evalBALin wG0 rb rj rt * (4 * EX_DEN) < rem4E * MA1920 then false
        else if !(slopesCheckLoop alpha_N rb rj rt (rem4E * SCALE_A) (4 * EX_DEN) 14) then false
        else
          let r_rem := max 1 (r_max - e0)
          let ksum_r := tailCapSumBlk MA_u W_lo rb rj rt (min (2 * rj) r_rem)
          !(4 * EX_DEN * ksum_r < rem4E * MA_u)
    if hit then true else canFitE0Loop24k b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max fuel (e0 + 1)

def canFitN24k (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (B J T s_lo r_max : ℕ) : Bool :=
  if s_lo == 0 then true
  else if J == 0 then false
  else
    let MA1920 := 1920 * MA_u * CAP_UNIT
    let emax := min ((s_lo + 3) / 4) (min (B / b_lo) (min (J / j_lo) (T / t_lo)))
    let sub1 := 4 * emax * (EX_DEN + ex_num)
    if sub1 < s_lo * EX_DEN then
      let rem0 := s_lo * EX_DEN
      let rem1 := s_lo * EX_DEN - sub1
      let b1 := B - emax * b_lo
      let j1 := J - emax * j_lo
      let t1 := T - emax * t_lo
      if evalBALin wG0 B J T * (4 * EX_DEN) < rem0 * MA1920 &&
         evalBALin wG0 b1 j1 t1 * (4 * EX_DEN) < rem1 * MA1920 then
        false
      else if slopesEndpointReject alpha_N B J T rem0 b1 j1 t1 rem1 14 then
        false
      else
        let ksum := tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max)
        if 4 * ksum < s_lo * MA_u then false
        else canFitE0Loop24k b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max (emax + 1) 0
    else
      let ksum := tailCapSumBlk MA_u W_lo B J T (min (2 * J) r_max)
      if 4 * ksum < s_lo * MA_u then false
      else canFitE0Loop24k b_lo j_lo t_lo W_lo MA_u MA1920 ex_num wG0 alpha_N B J T s_lo r_max (emax + 1) 0

def ambLbFast24k_shift (B J T shift : ℕ) : ℕ :=
  let Bb := min (min B 32160) (32160 - shift)
  let Jj := min J 13920
  let Tt := min T 4320
  if Bb < Jj then
    if Bb + shift < 28800 then exact4dUltra_lb Bb Bb Tt
    else
      let q2 := min Bb (28799 - shift)
      let base := exact4dUltra_lb q2 q2 Tt
      if Bb ≤ q2 then base
      else
        let qm := (q2 + Bb) / 2
        let cM := min (min (cap24000 (qm + shift)) Jj) q2
        let cB := min (min (cap24000 (Bb + shift)) Jj) qm
        base + (qm - q2) * polyJUltra_lb cM Tt + (Bb - qm) * polyJUltra_lb cB Tt
  else
    let qFlat_raw := max 28799 ((1041100 - 25 * Jj) / 26)
    let qFlat := qFlat_raw - shift
    let q2 := min Bb qFlat
    let base := if q2 < Jj then exact4dUltra_lb q2 q2 Tt else exact4dUltra_lb q2 Jj Tt
    if Bb ≤ q2 then base
    else
      let qm := (q2 + Bb) / 2
      let cM := min (min (cap24000 (qm + shift)) Jj) q2
      let cB := min (min (cap24000 (Bb + shift)) Jj) qm
      base + (qm - q2) * polyJUltra_lb cM Tt + (Bb - qm) * polyJUltra_lb cB Tt

def cutSlopes24k_v2 (B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut : ℕ) : ℕ × ℕ × ℕ :=
  let J0 := B2j - hj_lo; let T0 := B2t - ht_lo
  let B1 := B2b - hb_hi; let J1 := B2j - hj_hi; let T1 := B2t - ht_hi
  let mb :=
    if b_cut ≤ B1 then
      let cap_b := cap24000 B2b
      let u_b := min (min (B1 + 1) cap_b) J1
      polyJUltra_lb u_b T1
    else 0
  let mj :=
    if J0 ≤ 13920 then
      let qf_J0 := min 32160 ((1041100 - 25 * J0) / 26)
      let q_lo_j := if j_cut ≤ J1 then J0 else max J0 (b_cut + 1)
      if hb_lo + q_lo_j ≤ qf_J0 && q_lo_j ≤ B1 then
        (min B1 (qf_J0 - hb_lo) - q_lo_j + 1) * puNatUltra_lb (J1 + 1) T1
      else 0
    else 0
  let mt :=
    if 3 * T0 ≤ J1 && J1 ≤ 13920 then
      let qf_J1 := min 32160 ((1041100 - 25 * J1) / 26)
      let q_lo_t := if t_cut ≤ T1 then J1 else max J1 (b_cut + 1)
      if hb_lo + q_lo_t ≤ qf_J1 && q_lo_t ≤ B1 then
        let r := J1 - 3 * T0
        let h2 := r / 2
        (min B1 (qf_J1 - hb_lo) - q_lo_t + 1) * (h2 + 1) * (r + 1 - h2)
      else 0
    else 0
  (mb, mj, mt)

def greedySSlope24k (MA_u W_lo B J T r s_hi : ℕ) : ℕ :=
  let L := min (2 * J) r
  let W_h := B + 5 * J + 9 * T
  let j_flat := min L (if W_lo == 0 then 0 else (2 * W_h) / W_lo)
  let rem0 := s_hi * MA_u
  let (rem1, lin1) := greedyBlockStep r 0 j_flat (4 * MA_u) rem0 0
  let tot := 4 * r * r * MA_u
  let (j_end, final_rem, final_lin) :=
    if rem1 == 0 then
      (min ((s_hi + 3) / 4) j_flat, 0, lin1)
    else if L ≤ j_flat then
      (L, rem1, lin1)
    else
      let span := L - j_flat
      let b1 := j_flat + span / 4
      let b2 := j_flat + (2 * span) / 4
      let b3 := j_flat + (3 * span) / 4
      let (rem2, lin2) := greedyBlockStep r j_flat b1 (4 * tailCapU MA_u B J T (j_flat + 1)) rem1 lin1
      if rem2 == 0 then (b1, 0, lin2)
      else
        let (rem3, lin3) := greedyBlockStep r b1 b2 (4 * tailCapU MA_u B J T (b1 + 1)) rem2 lin2
        if rem3 == 0 then (b2, 0, lin3)
        else
          let (rem4, lin4) := greedyBlockStep r b2 b3 (4 * tailCapU MA_u B J T (b2 + 1)) rem3 lin3
          if rem4 == 0 then (b3, 0, lin4)
          else
            let (rem5, lin5) := greedyBlockStep r b3 L (4 * tailCapU MA_u B J T (b3 + 1)) rem4 lin4
            (L, rem5, lin5)
  if 0 < final_rem || tot < final_lin then 0
  else
    let je := max 1 j_end
    if 2 * je ≤ 2 * r + 1 then (2 * r + 1 - 2 * je) * MA_u else 0

def farkas4VerifyOne (ab aj at_ as_ lb lj lt ls Ln need Db Dj Dt Ds fk : ℕ) (strict : Bool) : Bool :=
  if Ln == 0 then if strict then false else decide (need == 0)
  else
    let (num, den) := match fk with
      | 0 => (ab, lb)
      | 1 => (aj, lj)
      | 2 => (at_, lt)
      | _ => (as_, ls)
    if fk < 4 && 0 < den && 0 < num then
      let cb := num * lb - den * ab
      let cj := num * lj - den * aj
      let ct := num * lt - den * at_
      let cs := num * ls - den * as_
      let exc := cb * Db + cj * Dj + ct * Dt + cs * Ds
      if strict then decide (den * need + exc < num * Ln)
      else decide (den * need + exc ≤ num * Ln)
    else false

def slopeCoeffs (k : ℕ) : ℕ × ℕ × ℕ :=
  match k with
  | 0 => (1, 5, 9)
  | 1 => (1, 10, 18)
  | 2 => (1, 20, 35)
  | 3 => (2, 5, 10)
  | 4 => (1, 3, 18)
  | 5 => (1, 8, 5)
  | 6 => (1, 5, 0)
  | 7 => (1, 10, 0)
  | 8 => (1, 16, 0)
  | 9 => (1, 25, 0)
  | 10 => (1, 40, 0)
  | 11 => (1, 70, 0)
  | 12 => (1, 2, 0)
  | _ => (1, 0, 0)

def verifyFarkasWit24k (b_lo j_lo t_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ab aj at_ as_ need lb_id fk : ℕ)
    (strict : Bool) : Bool :=
  let Db := hb_hi - hb_lo
  let Dj := hj_hi - hj_lo
  let Dt := ht_hi - ht_lo
  let Ds := if 0 < as_ then s_hi - s_lo else 0
  let s_ref := if 0 < as_ then s_hi else s_lo
  let E4 := 4 * (EX_DEN + ex_num)
  let ls := if 0 < as_ then 1 else 0
  if lb_id == 0 then
    let MA1920 := 1920 * MA_u * CAP_UNIT
    let wg0_g := wG0.1 * min b_lo j_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo
    let Cs := min ((EX_DEN + ex_num) * MA1920) (EX_DEN * wg0_g)
    let baseA := wG0.1 * hb_lo + wG0.2.1 * hj_lo + wG0.2.2 * ht_lo
    let LA := s_ref * Cs - E4 * baseA
    if !(farkas4VerifyOne ab aj at_ as_ (E4 * wG0.1) (E4 * wG0.2.1) (E4 * wG0.2.2) (ls * Cs) LA need Db Dj Dt Ds fk strict) then
      false
    else if hb_lo < hj_hi then
      let baseB := (wG0.1 + wG0.2.1) * hj_lo + wG0.2.2 * ht_lo
      let LB := s_ref * Cs - E4 * baseB
      farkas4VerifyOne ab aj at_ as_ 0 (E4 * (wG0.1 + wG0.2.1)) (E4 * wG0.2.2) (ls * Cs) LB need Db Dj Dt Ds fk strict
    else true
  else
    let fold := 15 ≤ lb_id
    let k := if fold then lb_id - 15 else lb_id - 1
    if 14 ≤ k then false
    else
      let ak := alpha_N[k]!
      if ak == 0 then false
      else
        let sk_g := slopeVal k b_lo j_lo t_lo
        let Cs := min ((EX_DEN + ex_num) * SCALE_A) (EX_DEN * ak * sk_g)
        let E4a := E4 * ak
        let sc := slopeCoeffs k
        if fold then
          if sc.2.2 == 0 then false
          else
            let nu := sc.2.2 / 3
            let sj' := sc.2.1 + nu
            let st' := sc.2.2 - 3 * nu
            let baseF := sc.1 * hb_lo + sj' * hj_lo + st' * ht_lo
            let LF := s_ref * Cs - E4a * baseF
            farkas4VerifyOne ab aj at_ as_ (E4a * sc.1) (E4a * sj') (E4a * st') (ls * Cs) LF need Db Dj Dt Ds fk strict
        else
          let baseK := sc.1 * hb_lo + sc.2.1 * hj_lo + sc.2.2 * ht_lo
          let LK := s_ref * Cs - E4a * baseK
          farkas4VerifyOne ab aj at_ as_ (E4a * sc.1) (E4a * sc.2.1) (E4a * sc.2.2) (ls * Cs) LK need Db Dj Dt Ds fk strict

def computeWf1ForM (W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m : ℕ) : ℕ :=
  let Wh_hi := hb_hi + 5 * hj_hi + 9 * ht_hi
  if m == 255 then W_r_need - Wh_hi
  else if m < r then
    let wt1 := (s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))
    let wt2 := if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))
    let wt := min wt1 wt2
    if wt < MA_u then
      let cw_tm := capInv8000 (MA_u - wt)
      let r_tm := r - m
      if r_tm == 1 then cw_tm else (r_tm * cw_tm + 1) / 2
    else 0
  else 0

def checkTag39_24k (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (r dim2 B2b B2j B2t s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi c0 w : ℕ) : Bool :=
  if s_lo == 0 || s_hi ≤ s_lo || B2b < hb_hi || B2j < hj_hi || B2t < ht_hi ||
     hb_hi < hb_lo || hj_hi < hj_lo || ht_hi < ht_lo then false
  else
    let B0 := B2b - hb_lo; let J0 := B2j - hj_lo; let T0 := B2t - ht_lo
    let B1 := B2b - hb_hi; let J1 := B2j - hj_hi
    let t_cut := (w >>> 6) &&& 8191
    let j_cut := (w >>> 19) &&& 16383
    let b_cut := (w >>> 33) &&& 32767
    let lb1 := (w >>> 48) &&& 31
    let fk1 := (w >>> 53) &&& 3
    let lb2 := (w >>> 55) &&& 31
    let fk2 := (w >>> 60) &&& 3
    if B0 < b_cut || J0 < j_cut || T0 < t_cut || j_cut < 3 * t_cut || B1 < J0 || J1 < 3 * T0 then false
    else
      let sq_hi := greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi
      let sq_sl := greedySSlope24k MA_u W_lo hb_hi hj_hi ht_hi r s_hi
      let lim_hi := sq_hi * (480 * CAP_UNIT)
      let c_s_bez := sq_sl * (480 * CAP_UNIT)
      let p := baLinWeights G b_cut j_cut t_cut
      let ba0 := evalBALin p B0 J0 T0
      let ok2 :=
        if ba0 < lim_hi then true
        else if lb2 == 31 then false
        else verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
          p.1 p.2.1 p.2.2 c_s_bez (ba0 - lim_hi) lb2 fk2 true
      if !ok2 then false
      else
        let lb_x := ambLbFast24k_shift b_cut j_cut t_cut hb_lo
        if c0 ≤ lb_x + (dim2 - 1) then true
        else if lb1 == 31 then false
        else
          let need1 := c0 - lb_x - (dim2 - 1)
          let sl := cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut
          verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
            sl.1 sl.2.1 sl.2.2 0 need1 lb1 fk1 false

def checkTag35_24k (b_lo j_lo t_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (r dim2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi c0 w : ℕ) : Bool :=
  if s_lo == 0 || s_hi ≤ s_lo || B2b < hb_hi || B2j < hj_hi || B2t < ht_hi ||
     hb_hi < hb_lo || hj_hi < hj_lo || ht_hi < ht_lo then false
  else
    let B0 := B2b - hb_lo; let J0 := B2j - hj_lo; let T0 := B2t - ht_lo
    let t_cut := (w >>> 6) &&& 8191
    let j_cut := (w >>> 19) &&& 16383
    let b_cut := (w >>> 33) &&& 32767
    let lb1 := (w >>> 48) &&& 31
    let fk1 := (w >>> 53) &&& 3
    let m_wf1 := (w >>> 55) &&& 255
    if B0 < b_cut || J0 < j_cut || T0 < t_cut || j_cut < 3 * t_cut then false
    else
      let wf1 := computeWf1ForM W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m_wf1
      if wf1 ≤ b_cut + 5 * j_cut + 9 * t_cut then false
      else
        let lb_x := ambLbFast24k_shift b_cut j_cut t_cut hb_lo
        if c0 ≤ lb_x + (dim2 - 1) then true
        else if lb1 == 31 then false
        else
          let need1 := c0 - lb_x - (dim2 - 1)
          let sl := cutSlopes24k_v2 B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi b_cut j_cut t_cut
          verifyFarkasWit24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
            sl.1 sl.2.1 sl.2.2 0 need1 lb1 fk1 false

def p16Pair : ℕ → ℕ × ℕ
  | 0  => (10, 12) | 1  => (9, 12) | 2  => (8, 12) | 3  => (6, 12)
  | 4  => (4, 12)  | 5  => (2, 12) | 6  => (0, 12) | 7  => (10, 11)
  | 8  => (8, 11)  | 9  => (6, 11) | 10 => (10, 10) | 11 => (8, 10)
  | 12 => (6, 10)  | 13 => (4, 10) | 14 => (8, 8)   | _  => (4, 8)

def expandTag36 (rb rj rt w : ℕ) : ℕ :=
  let pi := (w >>> 6) &&& 15
  let lb1 := (w >>> 10) &&& 31
  let fk1 := (w >>> 15) &&& 3
  let lb2 := (w >>> 17) &&& 31
  let fk2 := (w >>> 22) &&& 3
  let bmode := (w >>> 24) &&& 1
  let bval := (w >>> 25) &&& 32767
  let (pt, pj) := p16Pair pi
  let t_cut := rt * pt / 10
  let j_cut := 3 * t_cut + (rj - 3 * t_cut) * pj / 12
  let b_cut := if bmode == 0 then rb * bval / 256 else bval
  39 ||| ((t_cut &&& 8191) <<< 6) ||| ((j_cut &&& 16383) <<< 19) ||| ((b_cut &&& 32767) <<< 33) |||
    (lb1 <<< 48) ||| (fk1 <<< 53) ||| (lb2 <<< 55) ||| (fk2 <<< 60)

def expandTag37 (MA_u W_r_need r s_hi hb_hi hj_hi ht_hi rb rj rt w : ℕ) : ℕ :=
  let pi := (w >>> 6) &&& 15
  let lb1 := (w >>> 10) &&& 31
  let fk1 := (w >>> 15) &&& 3
  let m_wf1 := (w >>> 17) &&& 255
  let (pt, pj) := p16Pair pi
  let t_cut := rt * pt / 10
  let j_cut := 3 * t_cut + (rj - 3 * t_cut) * pj / 12
  let wf1 := computeWf1ForM W_r_need MA_u r s_hi hb_hi hj_hi ht_hi m_wf1
  let b_cut := if wf1 ≤ 5 * j_cut + 9 * t_cut then rb + 1 else min rb (wf1 - 1 - 5 * j_cut - 9 * t_cut)
  35 ||| ((t_cut &&& 8191) <<< 6) ||| ((j_cut &&& 16383) <<< 19) ||| ((b_cut &&& 32767) <<< 33) |||
    (lb1 <<< 48) ||| (fk1 <<< 53) ||| (m_wf1 <<< 55)

def checkTag31V2 (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (r dim2 B2b B2j B2t _s_lo s_hi hb_lo hj_lo ht_lo rc w : ℕ) : Bool :=
  let rem_s := if 4 * r ≤ s_hi then 0 else 4 * r - s_hi
  let rb := B2b - hb_lo; let rj := B2j - hj_lo; let rt := B2t - ht_lo
  let bs := (w >>> 33) &&& 32767
  let js := (w >>> 19) &&& 16383
  let ts := (w >>> 6) &&& 8191
  if rb < bs || rj < js || rt < ts then false
  else if rc < dim2 then true
  else
    let need := rc - dim2 + 1
    if ambLbFast24k bs js ts < need then false
    else 0 < rem_s && !(canFitN24k b_lo j_lo t_lo W_lo MA_u ex_num wG0 alpha_N bs js ts rem_s r)

def checkHStream24kV2 (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
    (r dim2 card2 B2b B2j B2t W_r_need : ℕ)
    (s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi : ℕ) : ℕ → List ℕ → Option (List ℕ)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, w :: rest =>
    let tag := w &&& 63
    if tag == 0 || tag == 40 then
      let sm := if tag == 40 then (s_lo + s_hi) / 2 else w >>> 6
      if sm == 0 then
        if s_lo == 0 && 1 < s_hi && hj_lo == 0 then
          match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            0 1 0 B2b 0 B2j 0 B2t fuel rest with
          | none => none
          | some rest1 =>
            checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              1 s_hi (max 1 hb_lo) hb_hi (max 2 hj_lo) hj_hi ht_lo ht_hi fuel rest1
        else if s_lo == 0 && 1 < s_hi then
          match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest with
          | none => none
          | some rest1 =>
            checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              1 s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
        else none
      else if s_lo < sm && sm < s_hi then
        match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 1 || tag == 41 then
      let bm := if tag == 41 then (hb_lo + hb_hi) / 2 else w >>> 6
      if hb_lo ≤ bm && bm < hb_hi then
        match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 2 || tag == 42 then
      let jm := if tag == 42 then (hj_lo + hj_hi) / 2 else w >>> 6
      if hj_lo ≤ jm && jm < hj_hi then
        match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 3 || tag == 43 then
      let tm := if tag == 43 then (ht_lo + ht_hi) / 2 else w >>> 6
      if ht_lo ≤ tm && tm < ht_hi then
        match checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24kV2 b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi (tm + 1) ht_hi fuel rest1
      else none
    else if tag == 11 then
      if 0 < s_lo && !(canFitN24k b_lo j_lo t_lo W_lo MA_u ex_num wG0 alpha_N hb_hi hj_hi ht_hi s_lo r) then
        some rest
      else none
    else if tag == 31 then
      let rb := B2b - hb_lo; let rj := B2j - hj_lo; let rt := B2t - ht_lo
      let rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
      if checkTag31V2 b_lo j_lo t_lo W_lo MA_u ex_num wG0 alpha_N r dim2 B2b B2j B2t s_lo s_hi hb_lo hj_lo ht_lo rc w then
        some rest
      else none
    else if tag == 39 || tag == 36 then
      let rb := B2b - hb_lo; let rj := B2j - hj_lo; let rt := B2t - ht_lo
      let rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
      let w39 := if tag == 36 then expandTag36 rb rj rt w else w
      if checkTag39_24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 B2b B2j B2t
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rc w39 then
        some rest
      else none
    else if tag == 35 || tag == 37 then
      let rb := B2b - hb_lo; let rj := B2j - hj_lo; let rt := B2t - ht_lo
      let rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
      let w35 := if tag == 37 then expandTag37 MA_u W_r_need r s_hi hb_hi hj_hi ht_hi rb rj rt w else w
      if checkTag35_24k b_lo j_lo t_lo MA_u ex_num wG0 alpha_N r dim2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rc w35 then
        some rest
      else none
    else
      match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
        s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi 1 [w] with
      | some [] => some rest
      | _ => none

def wCapCountN24kF (wSubF : ℕ → ℕ × ℕ × ℕ × ℕ) (r W_lo : ℕ) : ℕ :=
  let L := if r == 1 then W_lo else (r * W_lo + 1) / 2
  if B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 < L then 0
  else
    let idx := min (L / WSUB_STEP24000) 11720
    let entry := wSubF idx
    if entry.1 + 5 * entry.2.1 + 9 * entry.2.2.1 < L then S4_24000 - entry.2.2.2 else S4_24000

end Koala6978.Jet4.Subcase2bSound24k_V2
