import ProximityPrize.SubmissionLower.Rescue739Pure05
import ProximityPrize.SubmissionLower.Rescue739Pure06

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCertBase

abbrev S4_24000 : ℕ := 1911342284634230

abbrev B_MAX24000 : ℕ := 32160

abbrev J_MAX24000 : ℕ := 13920

abbrev T_MAX24000 : ℕ := 4320

abbrev WSUB_STEP24000 : ℕ := 12

def exact4dUltra_lb (b j t : ℕ) : ℕ :=
  let K := min (min t b) (j / 3)
  let n := K + 1
  let d1_2 := n * K
  let d2_6 := d1_2 * (2 * K + 1)
  let d3_4 := d1_2 * d1_2
  let C := j + 2
  let C2 := C * C
  let bb2 := 2 * b + 2
  let pos12 := 12 * bb2 * C2 * n + 6 * (C2 + 6 * j * C) * d1_2 + 18 * bb2 * d2_6 + 27 * d3_4
  let neg12 := 12 * j * C2 * n + 36 * bb2 * C * d1_2 + 2 * (9 * j + 6 * C) * d2_6 + 12 * n * (bb2 - j + n)
  (pos12 - neg12) / 96

def polyJUltra_lb (u T : ℕ) : ℕ :=
  let K := min T (u / 3)
  let n := K + 1
  let d1_2 := n * K
  let d2_6 := d1_2 * (2 * K + 1)
  let C := u + 2
  let pos := 6 * C * C * n + 9 * d2_6
  let neg := 18 * C * d1_2 + 6 * n
  (pos - neg) / 24

def ambLbFast24k (B J T : ℕ) : ℕ :=
  let Bb := min B 32160
  let Jj := min J 13920
  let Tt := min T 4320
  if Bb < Jj then exact4dUltra_lb Bb Bb Tt
  else
    let qFlat := max 28799 ((1041100 - 25 * Jj) / 26)
    let q2 := min Bb qFlat
    let base := exact4dUltra_lb q2 Jj Tt
    if Bb ≤ q2 then base
    else
      let qm := (q2 + Bb) / 2
      let cM := cap24000 qm
      let cB := cap24000 Bb
      base + (qm - q2) * polyJUltra_lb (min cM Jj) Tt + (Bb - qm) * polyJUltra_lb (min cB Jj) Tt

def capLinShift24000 (q shift : ℕ) : ℕ :=
  max (min 13920 ((211601797 - 5723 * shift - 5723 * q) / 3361)) (cap24000 q)

def flatSmallUB4 (B J T : ℕ) : ℕ :=
  let base := cappedNatPure 0 J T
  if B == 0 then base
  else
    let nblk := min B 4
    let tail := (List.range nblk).foldl (fun acc k =>
      let prev := (B * k) / nblk
      let cur  := (B * (k + 1)) / nblk
      acc + (cur - prev) * cappedNatPure cur J T) 0
    base + tail

def ambCount24000_ub4_shift (rb rj rt shift : ℕ) : ℕ :=
  let Bb := min rb 32160
  let Jj := min rj 13920
  let Tt := min rt 4320
  if Bb < 28800 then
    if Bb < Jj then min (flatSmallUB4 Bb Jj Tt) S4_24000
    else exact4dO1_8000 Bb Jj Tt
  else
    let rem := Bb - 28799
    let tail := (List.range 4).foldl (fun acc k =>
      let prev := 28799 + (rem * k) / 4
      let cur  := 28799 + (rem * (k + 1)) / 4
      acc + (cur - prev) * cappedNatPure (capLinShift24000 (prev + 1) shift) Jj Tt) 0
    exact4dO1_8000 28799 Jj Tt + tail

def greedyBlockStep (r a b cap4 rem lin : ℕ) : ℕ × ℕ :=
  if rem == 0 || b ≤ a || cap4 == 0 then (rem, lin)
  else
    let len := b - a
    let totCap := len * cap4
    let use := min rem totCap
    let q := use / cap4
    let remStep := use % cap4
    let fullSum := cap4 * q * (2 * (r - a) - q)
    let partSum := if remStep == 0 then 0 else remStep * (2 * (r - a - q - 1) + 1)
    (rem - use, lin + fullSum + partSum)

def greedySq4M_blk (MA_u W_lo B J T r s_hi : ℕ) : ℕ :=
  let L := min (2 * J) r
  let W_h := B + 5 * J + 9 * T
  let j_flat := min L (if W_lo == 0 then 0 else (2 * W_h) / W_lo)
  let rem0 := s_hi * MA_u
  let (rem1, lin1) := greedyBlockStep r 0 j_flat (4 * MA_u) rem0 0
  if rem1 == 0 || L ≤ j_flat then 4 * r * r * MA_u - lin1
  else
    let span := L - j_flat
    let b1 := j_flat + span / 4
    let b2 := j_flat + (2 * span) / 4
    let b3 := j_flat + (3 * span) / 4
    let (rem2, lin2) := greedyBlockStep r j_flat b1 (4 * tailCapU MA_u B J T (j_flat + 1)) rem1 lin1
    let (rem3, lin3) := greedyBlockStep r b1 b2 (4 * tailCapU MA_u B J T (b1 + 1)) rem2 lin2
    let (rem4, lin4) := greedyBlockStep r b2 b3 (4 * tailCapU MA_u B J T (b2 + 1)) rem3 lin3
    let (_, lin5)    := greedyBlockStep r b3 L  (4 * tailCapU MA_u B J T (b3 + 1)) rem4 lin4
    4 * r * r * MA_u - lin5

def puNatUltra_lb (u T : ℕ) : ℕ :=
  let K := min T (u / 3)
  let n := K + 1
  (2 * (u + 2) * n - (3 * n * K + 2 * n)) / 4

def cutSlopes24k (B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi : ℕ) : ℕ × ℕ × ℕ :=
  let J0 := B2j - hj_lo; let T0 := B2t - ht_lo
  let B1 := B2b - hb_hi; let J1 := B2j - hj_hi; let T1 := B2t - ht_hi
  let cap_b := cap24000 B2b
  let u_b := min (min (B1 + 1) cap_b) J1
  let mb := polyJUltra_lb u_b T1
  let mj :=
    if J0 ≤ 13920 then
      let qf_J0 := min 32160 ((1041100 - 25 * J0) / 26)
      if hb_lo + J0 ≤ qf_J0 && J0 ≤ B1 then
        (min B1 (qf_J0 - hb_lo) - J0 + 1) * puNatUltra_lb (J1 + 1) T1
      else 0
    else 0
  let mt :=
    if 3 * T0 ≤ J1 && J1 ≤ 13920 then
      let qf_J1 := min 32160 ((1041100 - 25 * J1) / 26)
      if hb_lo + J1 ≤ qf_J1 && J1 ≤ B1 then
        let r := J1 - 3 * T0
        let h2 := r / 2
        (min B1 (qf_J1 - hb_lo) - J1 + 1) * (h2 + 1) * (r + 1 - h2)
      else 0
    else 0
  (mb, mj, mt)

def farkas3VerifyOne (ab aj at_ lb lj lt Ln need Db Dj Dt fk : ℕ) : Bool :=
  let (num, den) := match fk with
    | 0 => (ab, lb)
    | 1 => (aj, lj)
    | _ => (at_, lt)
  if fk < 3 && 0 < den && 0 < num then
    let cb := num * lb - den * ab
    let cj := num * lj - den * aj
    let ct := num * lt - den * at_
    let exc := cb * Db + cj * Dj + ct * Dt
    decide (den * need + exc < num * Ln)
  else false

def checkTag37_24k (b_lo j_lo t_lo MA_u ex_num : ℕ) (wG0 : ℕ × ℕ × ℕ)
    (dim2 B2b B2j B2t s_lo hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi c0 fk : ℕ) : Bool :=
  if c0 < dim2 then true
  else
    let (mb, mj, mt) := cutSlopes24k B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
    let Db := hb_hi - hb_lo; let Dj := hj_hi - hj_lo; let Dt := ht_hi - ht_lo
    let E4 := 4 * (EX_DEN + ex_num)
    let MA1920 := 1920 * MA_u * CAP_UNIT
    let wg0_g := wG0.1 * min b_lo j_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo
    let Cs := min ((EX_DEN + ex_num) * MA1920) (EX_DEN * wg0_g)
    let baseA := wG0.1 * hb_lo + wG0.2.1 * hj_lo + wG0.2.2 * ht_lo
    let need := c0 - dim2
    let okA := (E4 * baseA < s_lo * Cs) &&
      farkas3VerifyOne mb mj mt (E4 * wG0.1) (E4 * wG0.2.1) (E4 * wG0.2.2) (s_lo * Cs - E4 * baseA) need Db Dj Dt fk
    if !okA then false
    else if hb_lo < hj_hi then
      let baseB := (wG0.1 + wG0.2.1) * hj_lo + wG0.2.2 * ht_lo
      (E4 * baseB < s_lo * Cs) &&
        farkas3VerifyOne mb mj mt 0 (E4 * (wG0.1 + wG0.2.1)) (E4 * wG0.2.2) (s_lo * Cs - E4 * baseB) need Db Dj Dt fk
    else true

def checkHStream24k (b_lo j_lo t_lo W_lo MA_u ex_num : ℕ) (G : BAGram) (wG0 : ℕ × ℕ × ℕ) (alpha_N : Array ℕ)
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
          match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            0 1 0 B2b 0 B2j 0 B2t fuel rest with
          | none => none
          | some rest1 =>
            checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              1 s_hi (max 1 hb_lo) hb_hi (max 2 hj_lo) hj_hi ht_lo ht_hi fuel rest1
        else if s_lo == 0 && 1 < s_hi then
          match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest with
          | none => none
          | some rest1 =>
            checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
              1 s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
        else none
      else if s_lo < sm && sm < s_hi then
        match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 1 || tag == 41 then
      let bm := if tag == 41 then (hb_lo + hb_hi) / 2 else w >>> 6
      if hb_lo ≤ bm && bm < hb_hi then
        match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 2 || tag == 42 then
      let jm := if tag == 42 then (hj_lo + hj_hi) / 2 else w >>> 6
      if hj_lo ≤ jm && jm < hj_hi then
        match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi fuel rest1
      else none
    else if tag == 3 || tag == 43 then
      let tm := if tag == 43 then (ht_lo + ht_hi) / 2 else w >>> 6
      if ht_lo ≤ tm && tm < ht_hi then
        match checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
          s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm fuel rest with
        | none => none
        | some rest1 =>
          checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N r dim2 card2 B2b B2j B2t W_r_need
            s_lo s_hi hb_lo hb_hi hj_lo hj_hi (tm + 1) ht_hi fuel rest1
      else none
    else if tag == 10 then
      if hj_hi < 3 * ht_lo || 2 * hb_hi + ht_hi < hj_lo || hb_hi < hb_lo || hj_hi < hj_lo || ht_hi < ht_lo then
        some rest
      else none
    else if tag == 11 then
      if 0 < s_lo && !(canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N hb_hi hj_hi ht_hi s_lo r) then
        some rest
      else none
    else
      let rb := B2b - hb_lo
      let rj := B2j - hj_lo
      let rt := B2t - ht_lo
      let rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
      if tag == 12 then
        if rc < dim2 then some rest else none
      else if tag == 37 then
        if 0 < s_lo && hb_lo ≤ hb_hi && hj_lo ≤ hj_hi && ht_lo ≤ ht_hi &&
           hb_hi ≤ B2b && hj_hi ≤ B2j && ht_hi ≤ B2t &&
           checkTag37_24k b_lo j_lo t_lo MA_u ex_num wG0 dim2 B2b B2j B2t s_lo
             hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rc ((w >>> 11) &&& 3)
        then some rest else none
      else
        let rem_s := if 4 * r ≤ s_hi then 0 else 4 * r - s_hi
        if tag == 13 then
          let MA1920 := 1920 * MA_u * CAP_UNIT
          if 0 < rem_s && (rj == 0 || evalBALin wG0 rb rj rt * 4 < rem_s * MA1920) then some rest else none
        else if 14 ≤ tag && tag < 28 then
          let k := tag - 14
          if 0 < rem_s && 4 * alpha_N[k]! * slopeVal k rb rj rt < rem_s * SCALE_A then some rest else none
        else
          let sq4M := if s_lo == 0 && hj_lo == 0 then
                        ((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4
                      else
                        greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi
          let limBez := sq4M * 480 * CAP_UNIT
          let wB2 := baLinWeights G rb rj rt
          let (bs, js, ts) :=
            if tag == 33 then
              let shi := w >>> 6
              ((rb * shi) / 256, (rj * shi) / 256, (rt * shi) / 256)
            else if tag == 34 then
              let idx := w >>> 6
              let ti := idx / 13
              let ji := idx % 13
              let t := (rt * ti) / 10
              let jmin := 3 * t
              let j := jmin + ((rj - jmin) * ji) / 12
              let jtCost := wB2.2.1 * j + wB2.2.2 * t
              let b :=
                if jtCost < limBez then
                  if 0 < wB2.1 then min rb ((limBez - jtCost - 1) / wB2.1) else rb
                else 0
              (b, j, t)
            else
              ((w >>> 33) &&& 32767, (w >>> 19) &&& 16383, (w >>> 6) &&& 8191)
          let m := (w >>> 48) &&& 255
          if rb < bs || rj < js || rt < ts then none
          else if rc < dim2 then some rest
          else
            let need := rc - dim2 + 1
            if ambLbFast24k bs js ts < need then none
            else if tag == 30 || tag == 33 || tag == 34 then
              if evalBALin wB2 bs js ts < limBez then some rest else none
            else if tag == 31 then
              if 0 < rem_s && !(canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N bs js ts rem_s r) then some rest else none
            else if tag == 32 then
              let Wh_hi := hb_hi + 5 * hj_hi + 9 * ht_hi
              let Wf1 :=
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
              if bs + 5 * js + 9 * ts < Wf1 then some rest else none
            else none

end Koala6978.Jet4.Subcase2bCertBase24k
