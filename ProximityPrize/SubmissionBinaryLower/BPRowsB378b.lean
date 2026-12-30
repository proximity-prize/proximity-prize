import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BPRowsB378
import ProximityPrize.SubmissionBinaryLower.TransferF73
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
-- BPROWS77 {
def bpRdeep2 : Rate:=⟨6939399,4130270,393693,1906817,107903,728414,22467⟩
theorem bpLdeep2k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633227*xC-158310*y+5162840*ρ-3999981*τ+6939399:=by
 obtain ⟨_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,_,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,_,_,f23,⟨f27,f27_1⟩,_,⟨f29,f29_1⟩,_,_,_,f36,f37,f97,_,⟨_,f110_1⟩,_,f112,⟨f113,f113_1⟩,⟨f114,f114_1⟩,_,_,_,_,⟨gC,_⟩,⟨g1,g1_1⟩,_,_,_,_,_,_,⟨g8,_⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633227*xC+158310*y-5162840*ρ+3999981*τ-6939400 := by clear * - bad0;omega
 obtain f23|f23|f23:=f23
 ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·linarith only[bad,f10,f13,f14,f15,f20_1,f23,f4_1,f9]
  ·linarith only[f20,f23]
 ·obtain f36|f36|f36|f36|f36|f36|f36|f36:=f36
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f4_1,f5,f9]
  ·linarith only[f13,f19,f36,f6,f7]
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f4_1,f5,f9]
  ·linarith only[f112,f19,f23,f36,f7]
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f5,f6,f9,g8,gC]
  ·linarith only[f112,f13,f19,f23,f36,f6,f7]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f13,f19,f37,f6,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f112,f19,f23,f37,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,f23,f36,f37,f6,f7]
   ·obtain h1|h1:=lt_or_ge x4 0
    ·linarith only[f29_1,f37,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[bad,f10,f114_1,f13,f15,f19,f23,f27,f37,f5,f6,f9,h2]
     ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h2]
   ·obtain h3|h3:=lt_or_ge x3 0
    ·linarith only[f27_1,f36,h3]
    ·obtain h4|h4:=lt_or_ge x6 1
     ·linarith only[bad,f10,f114_1,f13,f15,f19,f23,f36,f5,f6,f9,h4]
     ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h4]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f13,f19,f37,f6,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f112,f19,f23,f37,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,f19,f23,f37,f6,f7]
   ·obtain h5|h5:=lt_or_ge x4 0
    ·linarith only[f29_1,f37,h5]
    ·obtain h6|h6:=lt_or_ge x6 1
     ·linarith only[bad,f10,f114_1,f13,f15,f19,f23,f27,f29,f5,f6,f9,h5,h6]
     ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h6]
   ·obtain h7|h7:=lt_or_ge t 1
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[bad,f10,f13,f15,f19,f20,f23,f5,f6,f9,h7]
     ·linarith only[bad,f10,f13,f15,f16,f20_1,f23,f5,f6,f9,h7]
    ·obtain h8|h8:=lt_or_ge x6 1
     ·linarith only[f114_1,h7,h8]
     ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h8]
 ·obtain f36|f36|f36|f36|f36|f36|f36|f36:=f36
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f4_1,f5,f9]
  ·linarith only[f13,f19,f36,f6,f7]
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f4_1,f5,f9]
  ·linarith only[bad,f10,f13,f14,f15,f19,f36,f4,f5,f9]
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f5,f6,f9,g8,gC]
  ·linarith only[bad,f10,f13,f15,f19,f23,f36,f5,f6,f7,f9]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f13,f19,f37,f6,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[bad,f10,f112,f14,f15,f19,f36,f37,f5,f6_1,f9]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,f14,f36,f37,f6,f7]
   ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
    ·obtain h9|h9:=lt_or_ge x1 1
     ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f23,f4_1,f5,f9,h9]
     ·linarith only[f11,f97,h9]
    ·linarith only[bad,f10,f13,f16,f19_1,f23,f27,f37,f4_1,f6_1,f9,f97]
    ·obtain h10|h10:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h10]
     ·obtain h11|h11:=lt_or_ge x5 0
      ·linarith only[f113_1,f36,f97,h11]
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f4_1,f5,f9]
       ·obtain h12|h12:=lt_or_ge x1 1
        ·linarith only[f11_1,f20,h12]
        ·linarith only[bad,f10,f11,f113,f13,f16,f19_1,f4_1,f6,f9,f97,h11,h12]
    ·linarith only[bad,f10,f14,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97]
    ·obtain h13|h13:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h13]
     ·obtain h14|h14:=lt_or_ge x5 0
      ·linarith only[bad,f10,f113_1,f14,f16,f19_1,f23,f36,f4_1,f6_1,f9,h14]
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f4_1,f5,f9]
       ·obtain h15|h15:=lt_or_ge x1 1
        ·linarith only[f11_1,f20,h15]
        ·linarith only[bad,f10,f11,f113,f13,f16,f19_1,f4_1,f9,f97,h14,h15]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f9,f97]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f36,f4_1,f6_1,f9,f97]
    ·linarith only[bad,f10,f14,f15,f19_1,f23,f4_1,f9,f97,g8,gC]
    ·linarith only[f19,f97]
    ·linarith only[f19_1,f97]
   ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
    ·obtain h16|h16:=lt_or_ge x1 1
     ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f23,f4_1,f5,f9,h16]
     ·linarith only[f11,f97,h16]
    ·linarith only[bad,f10,f13,f16,f19_1,f23,f36,f4_1,f6_1,f9,f97]
    ·obtain h17|h17:=lt_or_ge x3 0
     ·linarith only[f27_1,f36,h17]
     ·obtain h18|h18:=lt_or_ge x5 0
      ·linarith only[f113_1,f36,f97,h18]
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f4_1,f5,f9]
       ·obtain h19|h19:=lt_or_ge x1 1
        ·linarith only[f11_1,f20,h19]
        ·linarith only[bad,f10,f11,f113,f13,f16,f19_1,f4_1,f6,f9,f97,h18,h19]
    ·linarith only[bad,f10,f14,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97]
    ·obtain h20|h20:=lt_or_ge x3 0
     ·linarith only[f27_1,f36,h20]
     ·obtain h21|h21:=lt_or_ge x5 0
      ·linarith only[bad,f10,f113_1,f14,f16,f19_1,f23,f27,f4_1,f6_1,f9,h20,h21]
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f4_1,f5,f9]
       ·obtain h22|h22:=lt_or_ge x1 1
        ·linarith only[f11_1,f20,h22]
        ·linarith only[bad,f10,f11,f113,f13,f16,f19_1,f4_1,f9,f97,h21,h22]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f9,f97]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f36,f4_1,f6_1,f9,f97]
    ·linarith only[bad,f10,f14,f15,f19_1,f23,f4_1,f9,f97,g8,gC]
    ·linarith only[f19,f97]
    ·linarith only[f19_1,f97]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f13,f19,f37,f6,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[bad,f10,f13,f14,f15,f19,f37,f4,f5,f9]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f6,f9,g8,gC]
   ·linarith only[bad,f10,f13,f15,f19,f23,f37,f5,f6,f7,f9]
   ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
    ·obtain h23|h23:=lt_or_ge x1 1
     ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f23,f4_1,f5,f9,h23]
     ·linarith only[f11,f97,h23]
    ·linarith only[bad,f10,f13,f16,f19_1,f23,f27,f37,f4_1,f6_1,f9,f97]
    ·obtain h24|h24:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h24]
     ·obtain h25|h25:=lt_or_ge x5 0
      ·linarith only[f113_1,f27,f37,f97,h25]
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f4_1,f5,f9]
       ·obtain h26|h26:=lt_or_ge x1 1
        ·linarith only[f11_1,f20,h26]
        ·linarith only[bad,f10,f11,f113,f13,f16,f19_1,f4_1,f6,f9,f97,h25,h26]
    ·linarith only[bad,f10,f14,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97]
    ·obtain h27|h27:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h27]
     ·obtain h28|h28:=lt_or_ge x5 0
      ·linarith only[bad,f10,f113_1,f14,f16,f19_1,f23,f27,f37,f4_1,f6_1,f9,h28]
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f4_1,f5,f9]
       ·obtain h29|h29:=lt_or_ge x1 1
        ·linarith only[f11_1,f20,h29]
        ·linarith only[bad,f10,f11,f113,f13,f16,f19_1,f4_1,f9,f97,h28,h29]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f9,f97]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f27,f37,f4_1,f6_1,f9,f97]
    ·linarith only[bad,f10,f14,f15,f19_1,f23,f4_1,f9,f97,g8,gC]
    ·linarith only[f19,f97]
    ·linarith only[f19_1,f97]
   ·obtain h30|h30:=lt_or_ge t 1
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f4_1,f5,f9]
     ·obtain h31|h31:=lt_or_ge x3 (-1)
      ·obtain h32|h32:=lt_or_ge ρ 1
       ·linarith only[f14,f20_1,f23,f36,f6,h31,h32]
       ·obtain f17|f17|f17:=f17
        ·linarith only[bad,f10,f13,f16,f17,f19_1,f5,f7,f9,h32]
        ·obtain h33|h33:=lt_or_ge x1 3
         ·linarith only[f11_1,f17,h33]
         ·linarith only[bad,f10,f11,f13,f14,f16,f20_1,f5,f6,f9,h30,h33]
        ·linarith only[bad,f10,f13,f14,f17,f20_1,f5,f6,f9,h30,h32]
      ·obtain h34|h34:=lt_or_ge x4 0
       ·linarith only[f37,h31,h34]
       ·linarith only[bad,f10,f13,f15,f19_1,f20,f27,f29,f5,f6,f9,h30,h34]
    ·obtain h35|h35:=lt_or_ge x6 1
     ·linarith only[f114_1,h30,h35]
     ·obtain h36|h36:=lt_or_ge x8 1
      ·linarith only[bad,f10,f114,f14,f15,f16,f19_1,f4_1,f6_1,f9,g1_1,h35,h36]
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1,h35,h36]
       ·linarith only[bad,f10,f114,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1,h35,h36]
       ·linarith only[f114,f97,h35]
       ·linarith only[bad,f10,f14,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97]
       ·linarith only[bad,f10,f114,f15,f16,f23,f4_1,f6_1,f9,f97,g1,h35,h36]
       ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f9,f97]
       ·linarith only[bad,f10,f114,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1,h35,h36]
       ·linarith only[bad,f10,f15,f16,f19_1,f23,f4_1,f9,f97,g1,h36]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
theorem bpSdeep2k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  258142*((8*a+20*ρ-8*τ))+1934864*(H)-158310*(y)-1934845*(τ)+2633227*(ucQ76 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))+6939399:=by
 have hL:=bpLdeep2k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep0 s dv info lev)
 linarith only[hL]
theorem bpLdeep2k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bpHdeep1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0 ≤ 1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633227*xC-158310*y+5162840*ρ-3999981*τ+4130270:=by
 obtain ⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,_,⟨f19,f19_1⟩,f20,f21,f22,f26,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,_,⟨f35,f35_1⟩,_,_,_,f42,f43,f97,_,_,⟨f111,_⟩,_,_,⟨_,f114_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,⟨g4,_⟩,_,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633227*xC+158310*y-5162840*ρ+3999981*τ-4130271 := by clear * - bad0;omega
 obtain f26|⟨f26,f26_1⟩:=f26
 ·obtain f21|f21|f21|f21:=f21
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain h1|h1:=lt_or_ge x5 0
    ·linarith only[f13,f19,f21,f26,f33_1,f6,f7,h1]
    ·obtain h2|h2:=lt_or_ge x6 0
     ·linarith only[f35_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge ρ 0
      ·obtain h4|h4:=lt_or_ge a 2
       ·linarith only[f26,f8,h3,h4]
       ·obtain h5|h5:=lt_or_ge x1 1
        ·linarith only[g2_1,h4,h5]
        ·obtain h6|h6:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,h4,h6]
         ·obtain f22|f22:=f22
          ·linarith only[f21,f22]
          ·obtain h7|h7:=lt_or_ge x6 1
           ·linarith only[bad,f10,f15,f19,f21,f26,f32,f33_1,f35_1,f3_1,f6_1,f9,h5,h6,h7]
           ·obtain h8|h8:=lt_or_ge x3 2
            ·linarith only[bad,f10,f15,f19,f21,f26,f31_1,f33,f35,f4_1,f6_1,f9,h7,h8]
            ·obtain h9|h9:=lt_or_ge x4 2
             ·linarith only[bad,f10,f111,f114_1,f13,f15,f20_1,f3_1,f8,f9,g2_1,g4,h8,h9]
             ·obtain h10|h10:=lt_or_ge x6 2
              ·linarith only[f31,f32,g7_1,h10,h8,h9]
              ·obtain h11|h11:=lt_or_ge x3 3
               ·linarith only[bad,f10,f15,f19,f21,f22,f31_1,f4_1,f6_1,f9,g7,h10,h11]
               ·linarith only[bad,f10,f13,f15,f20_1,f21,f22,f31,f4_1,f9,h11]
      ·linarith only[bad,f10,f13,f15,f20_1,f21,f5,f6_1,f9,g7,h2,h3]
   ·linarith only[f20,f21]
  ·obtain f42|f42|f42|f42|f42|f42|f42|f42:=f42
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain h12|h12:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f15,f20_1,f21,f26,f4_1,f8,f9,h12]
     ·linarith only[bad,f10,f13,f15,f20_1,f42,f5,f7,f9,h12]
    ·linarith only[f20,f42]
   ·linarith only[f13,f19,f42,f6,f7]
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain h13|h13:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f15,f20_1,f21,f26,f4_1,f8,f9,h13]
     ·linarith only[bad,f10,f13,f15,f20,f20_1,f5,f7,f9,h13]
    ·linarith only[f20,f26,f42,f7]
   ·linarith only[f19,f26,f42,f7,f8]
   ·linarith only[bad,f10,f13,f15,f19_1,f26,f42,f5,f6,f9,g8,gC]
   ·linarith only[f13,f19,f26,f42,f6,f7,f8]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h14|h14:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f15,f20_1,f21,f26,f4_1,f8,f9,h14]
      ·linarith only[bad,f10,f13,f15,f20_1,f42,f43,f5,f6_1,f9,h14]
     ·linarith only[f20,f43]
    ·linarith only[f13,f19,f43,f6,f7]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h15|h15:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f15,f20_1,f21,f26,f4_1,f8,f9,h15]
      ·linarith only[bad,f10,f13,f15,f20,f20_1,f42,f5,f6_1,f9,h15]
     ·linarith only[f20,f26,f43,f7]
    ·linarith only[f19,f26,f43,f7,f8]
    ·linarith only[bad,f10,f13,f15,f19_1,f26,f43,f5,f6,f9,g8,gC]
    ·linarith only[f13,f26,f42,f43,f6,f7,f8]
    ·obtain h16|h16:=lt_or_ge x1 1
     ·obtain h17|h17:=lt_or_ge x6 0
      ·linarith only[f35_1,f43,h17]
      ·obtain h18|h18:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h19|h19:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h18,h19]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f43,f5,f6_1,f9,h19]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f42,f5,f6,f9,h18]
       ·obtain h20|h20:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f3,f31_1,f33,f43,f4_1,f6_1,f9,h16,h20]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f4_1,f6_1,f9,g2_1,h16,h18]
         ·linarith only[bad,f10,f15,f19_1,f20,f3,f31,f4_1,f6_1,f9,h16,h18,h20]
     ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
      ·obtain h21|h21:=lt_or_ge x2 1
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f3_1,f4_1,f9,gdv,h16,h21]
       ·linarith only[f11,f97,h21]
      ·obtain h22|h22:=lt_or_ge x2 2
       ·linarith only[f11_1,f97,h22]
       ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f42,f4_1,f6_1,f9,h22]
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f4_1,f9,h16]
       ·obtain h23|h23:=lt_or_ge x3 0
        ·linarith only[f31_1,f42,f97,h23]
        ·obtain h24|h24:=lt_or_ge x4 1
         ·linarith only[f13,f20_1,f32_1,f6,g2,h16,h24]
         ·linarith only[f32,f97,h24]
      ·linarith only[bad,f10,f15,f16,f19_1,f21,f26,f4_1,f6_1,f9,f97]
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f13,f15,f19,f20,f21,f3_1,f9,f97,h16]
       ·obtain h25|h25:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f20_1,f26,f31_1,f3_1,f42,f6_1,f9,f97,h16,h25]
        ·obtain h26|h26:=lt_or_ge x4 1
         ·linarith only[f13,f20_1,f32_1,f6,g2,h16,h26]
         ·linarith only[bad,f10,f15,f20_1,f26,f31,f32,f3_1,f6_1,f9,f97,h16,h25,h26]
      ·obtain h27|h27:=lt_or_ge x1 2
       ·linarith only[f19_1,f97,g2_1,h27]
       ·obtain h28|h28:=lt_or_ge t 3
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f19,f20,f21,f3_1,f6,f9,h27,h28]
         ·linarith only[bad,f10,f13,f15,f16,f20_1,f21,f6,f9,g1,h27,h28]
        ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f4_1,f6_1,f9,h27,h28]
      ·linarith only[bad,f10,f13,f16,f19_1,f3_1,f42,f4_1,f6_1,f9,f97,h16]
      ·linarith only[bad,f10,f15,f19_1,f21,f26,f3_1,f4_1,f9,f97,h16]
      ·linarith only[f19,f97]
      ·linarith only[f19_1,f97]
    ·obtain h29|h29:=lt_or_ge x1 1
     ·obtain h30|h30:=lt_or_ge x5 0
      ·linarith only[f33_1,f42,h30]
      ·obtain h31|h31:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h32|h32:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h31,h32]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f5,f6_1,f9,h30,h32]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f33,f5,f6,f9,h30,h31]
       ·obtain h33|h33:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f31_1,f42,f4_1,f6_1,f9,g2_1,h29,h33]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f4_1,f6_1,f9,g2_1,h29,h31]
         ·linarith only[bad,f10,f15,f19_1,f20,f31,f4_1,f6_1,f9,g2_1,h29,h31,h33]
     ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
      ·obtain h34|h34:=lt_or_ge x2 1
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f3_1,f4_1,f9,gdv,h29,h34]
       ·linarith only[f11,f97,h34]
      ·obtain h35|h35:=lt_or_ge x2 2
       ·linarith only[f11_1,f97,h35]
       ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f42,f4_1,f6_1,f9,h35]
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f4_1,f9,h29]
       ·obtain h36|h36:=lt_or_ge x3 0
        ·linarith only[f31_1,f42,f97,h36]
        ·obtain h37|h37:=lt_or_ge x4 1
         ·linarith only[f13,f20_1,f32_1,f6,g2,h29,h37]
         ·linarith only[f32,f97,h37]
      ·linarith only[bad,f10,f15,f16,f19_1,f21,f26,f4_1,f6_1,f9,f97]
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f13,f15,f19,f20,f21,f3_1,f9,f97,h29]
       ·obtain h38|h38:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f20_1,f26,f31_1,f3_1,f42,f6_1,f9,f97,h29,h38]
        ·obtain h39|h39:=lt_or_ge x4 1
         ·linarith only[f13,f20_1,f32_1,f6,g2,h29,h39]
         ·linarith only[bad,f10,f15,f20_1,f26,f31,f32,f3_1,f6_1,f9,f97,h29,h38,h39]
      ·obtain h40|h40:=lt_or_ge x1 2
       ·linarith only[f19_1,f97,g2_1,h40]
       ·obtain h41|h41:=lt_or_ge t 3
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f19,f20,f21,f3_1,f6,f9,h40,h41]
         ·linarith only[bad,f10,f13,f15,f16,f20_1,f21,f6,f9,g1,h40,h41]
        ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f4_1,f6_1,f9,h40,h41]
      ·linarith only[bad,f10,f13,f16,f19_1,f3_1,f42,f4_1,f6_1,f9,f97,h29]
      ·linarith only[bad,f10,f15,f19_1,f21,f26,f3_1,f4_1,f9,f97,h29]
      ·linarith only[f19,f97]
      ·linarith only[f19_1,f97]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h42|h42:=lt_or_ge x6 0
      ·linarith only[f13,f19,f26,f35_1,f42,f43,f6,f7,h42]
      ·obtain h43|h43:=lt_or_ge ρ 0
       ·linarith only[bad,f10,f15,f20_1,f21,f26,f4_1,f8,f9,h43]
       ·linarith only[bad,f10,f13,f15,f20_1,f43,f5,f6_1,f9,g7,h42,h43]
     ·linarith only[f20,f43]
    ·linarith only[f13,f19,f43,f6,f7]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h44|h44:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f15,f20_1,f21,f26,f4_1,f8,f9,h44]
      ·linarith only[bad,f10,f13,f15,f20,f20_1,f5,f7,f9,h44]
     ·linarith only[f20,f26,f43,f7]
    ·linarith only[f19,f26,f43,f7,f8]
    ·linarith only[bad,f10,f13,f15,f19_1,f26,f43,f5,f6,f9,g8,gC]
    ·linarith only[f13,f19,f26,f43,f6,f7,f8]
    ·obtain h45|h45:=lt_or_ge x1 1
     ·obtain h46|h46:=lt_or_ge x6 0
      ·linarith only[f35_1,f43,h46]
      ·obtain h47|h47:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h48|h48:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h47,h48]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f43,f5,f6_1,f9,h48]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f33,f43,f5,f6,f9,h47]
       ·obtain h49|h49:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f3,f31_1,f33,f43,f4_1,f6_1,f9,h45,h49]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f3,f4_1,f6_1,f9,h45,h47]
         ·linarith only[bad,f10,f15,f19_1,f20,f31,f4_1,f6_1,f9,g2_1,h45,h47,h49]
     ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
      ·obtain h50|h50:=lt_or_ge x2 1
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f3_1,f4_1,f9,gdv,h45,h50]
       ·linarith only[f11,f97,h50]
      ·obtain h51|h51:=lt_or_ge x2 2
       ·linarith only[f11_1,f97,h51]
       ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f33,f43,f4_1,f6_1,f9,h51]
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f4_1,f9,h45]
       ·obtain h52|h52:=lt_or_ge x3 0
        ·linarith only[f31_1,f33,f43,f97,h52]
        ·obtain h53|h53:=lt_or_ge x4 1
         ·linarith only[f13,f20_1,f32_1,f6,g2,h45,h53]
         ·linarith only[f32,f97,h53]
      ·linarith only[bad,f10,f15,f16,f19_1,f21,f26,f4_1,f6_1,f9,f97]
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f13,f15,f19,f20,f21,f3_1,f9,f97,h45]
       ·obtain h54|h54:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f20_1,f26,f31_1,f33,f3_1,f43,f6_1,f9,f97,h45,h54]
        ·obtain h55|h55:=lt_or_ge x4 1
         ·linarith only[f13,f20_1,f32_1,f6,g2,h45,h55]
         ·linarith only[bad,f10,f15,f20_1,f26,f31,f32,f3_1,f6_1,f9,f97,h45,h54,h55]
      ·obtain h56|h56:=lt_or_ge x1 2
       ·linarith only[f19_1,f97,g2_1,h56]
       ·obtain h57|h57:=lt_or_ge t 3
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f19,f20,f21,f3_1,f6,f9,h56,h57]
         ·linarith only[bad,f10,f13,f15,f16,f20_1,f21,f6,f9,g1,h56,h57]
        ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f4_1,f6_1,f9,h56,h57]
      ·linarith only[bad,f10,f13,f16,f19_1,f33,f3_1,f43,f4_1,f6_1,f9,f97,h45]
      ·linarith only[bad,f10,f15,f19_1,f21,f26,f3_1,f4_1,f9,f97,h45]
      ·linarith only[f19,f97]
      ·linarith only[f19_1,f97]
    ·obtain h58|h58:=lt_or_ge t 1
     ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·obtain h59|h59:=lt_or_ge ρ 0
       ·linarith only[f19,f21,f6,f8,h58,h59]
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f4,f5,f9,h59]
      ·obtain h60|h60:=lt_or_ge ρ 1
       ·linarith only[f13,f20,f20_1,f26,f6,h58,h60]
       ·obtain f17|f17|f17:=f17
        ·obtain h61|h61:=lt_or_ge x2 2
         ·obtain h62|h62:=lt_or_ge x6 0
          ·linarith only[f11_1,f13,f20_1,f42,f43,f6,f7,h60,h61,h62]
          ·linarith only[bad,f10,f13,f15,f19_1,f5,f6,f9,g7,h58,h60,h62]
         ·linarith only[f11,f17,h61]
        ·obtain h63|h63:=lt_or_ge x2 3
         ·linarith only[f11_1,f17,h63]
         ·obtain h64|h64:=lt_or_ge x3 (-4)
          ·obtain h65|h65:=lt_or_ge x6 (-2)
           ·linarith only[bad,f10,f13,f16,f20_1,f26,f42,f43,f5,f6,f9,h58,h65]
           ·linarith only[f31_1,g7,h58,h64,h65]
          ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f5,f6,f9,h58,h63,h64]
        ·linarith only[bad,f10,f13,f17,f20_1,f26,f5,f6,f9,h58,h60]
     ·obtain h66|h66:=lt_or_ge x4 1
      ·linarith only[f32_1,h58,h66]
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·linarith only[bad,f10,f15,f19_1,f21,f26,f32,f4_1,f6_1,f9,f97,h66]
       ·obtain h67|h67:=lt_or_ge x2 2
        ·linarith only[f11_1,f97,h67]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f11,f17,h67]
         ·linarith only[bad,f10,f16,f17,f19_1,f21,f26,f32,f4_1,f6_1,f9,h66]
         ·linarith only[bad,f10,f11,f17,f19_1,f21,f26,f32,f4_1,f6_1,f9,h66,h67]
       ·linarith only[f32,f97,h66]
       ·linarith only[bad,f10,f15,f16,f19_1,f21,f26,f4_1,f6_1,f9,f97]
       ·obtain h68|h68:=lt_or_ge x1 1
        ·linarith only[bad,f10,f15,f16,f19_1,f26,f3,f32,f4_1,f6_1,f9,h66,h68]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f19,f20,f21,f32,f3_1,f6_1,f9,f97,h66,h68]
         ·linarith only[bad,f10,f15,f16,f20_1,f26,f32,f3_1,f6_1,f9,f97,h66,h68]
       ·obtain h69|h69:=lt_or_ge x1 2
        ·linarith only[f19_1,f97,g2_1,h69]
        ·obtain h70|h70:=lt_or_ge t 3
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[bad,f10,f13,f15,f19,f20,f21,f3_1,f6,f9,h69,h70]
          ·linarith only[bad,f10,f13,f15,f16,f20_1,f21,f6,f9,g1,h69,h70]
         ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f4_1,f6_1,f9,h69,h70]
       ·linarith only[bad,f10,f16,f19_1,f21,f26,f32,f4_1,f6_1,f9,f97,h66]
       ·linarith only[bad,f10,f15,f19_1,f21,f26,f32,f4_1,f6_1,f9,f97,h66]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain h71|h71:=lt_or_ge x5 0
    ·linarith only[f13,f19,f20,f26,f33_1,f6,f7,h71]
    ·obtain h72|h72:=lt_or_ge x6 0
     ·linarith only[f35_1,h71,h72]
     ·obtain h73|h73:=lt_or_ge x1 1
      ·obtain h74|h74:=lt_or_ge ρ 0
       ·linarith only[f26,f8,g2_1,h73,h74]
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f5,f6_1,f9,h71,h74]
      ·obtain h75|h75:=lt_or_ge x4 1
       ·linarith only[f13,f19,f32_1,f6,g2,h73,h75]
       ·obtain f22|f22:=f22
        ·linarith only[f20,f22]
        ·obtain h76|h76:=lt_or_ge x6 1
         ·linarith only[f19,f20,f21,f32,f6_1,g2,g7_1,h73,h75,h76]
         ·obtain h77|h77:=lt_or_ge x3 2
          ·linarith only[bad,f10,f15,f19,f20,f21,f31_1,f4_1,f6_1,f9,g7,h76,h77]
          ·obtain h78|h78:=lt_or_ge x4 2
           ·linarith only[bad,f10,f114_1,f13,f15,f20_1,f31,f4_1,f6,f8,f9,h77,h78]
           ·obtain h79|h79:=lt_or_ge x6 2
            ·linarith only[f31,f32,g7_1,h77,h78,h79]
            ·obtain h80|h80:=lt_or_ge x3 3
             ·linarith only[bad,f10,f15,f19,f20,f21,f31_1,f33,f35,f4_1,f6_1,f9,h79,h80]
             ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f31,f4_1,f9,h80]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·linarith only[f20,f43]
    ·linarith only[f13,f20_1,f43,f6,f7]
    ·linarith only[f13,f20,f21,f43,f7]
    ·linarith only[f13,f20,f20_1,f21,f43,f7]
    ·linarith only[f13,f19_1,f20,f43,f6,f7]
    ·linarith only[f13,f20,f20_1,f21,f43,f6,f7]
    ·obtain h81|h81:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h81]
     ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f33,f43,f4_1,f6_1,f9,h81]
    ·obtain h82|h82:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h82]
     ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f5,f9,h82]
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain h83|h83:=lt_or_ge x5 0
    ·linarith only[f13,f19,f20,f26,f33_1,f6,f7,h83]
    ·obtain h84|h84:=lt_or_ge x6 0
     ·linarith only[f35_1,h83,h84]
     ·obtain h85|h85:=lt_or_ge x5 1
      ·obtain h86|h86:=lt_or_ge ρ 0
       ·obtain h87|h87:=lt_or_ge a 2
        ·linarith only[f26,f8,h86,h87]
        ·linarith only[f13,f19,f20,f26,f33_1,f6,h85,h87]
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f5,f6_1,f9,h83,h86]
      ·obtain h88|h88:=lt_or_ge x4 1
       ·linarith only[bad,f10,f13,f15,f20_1,f32_1,f33,f5,f6,f8,f9,h85,h88]
       ·linarith only[bad,f10,f13,f15,f20_1,f21,f32,f4_1,f6_1,f8,f9,h88]
   ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f4_1,f5,f9]
 ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
  ·linarith only[f26_1,f43]
  ·linarith only[f19,f26,f43,f6,f7]
  ·linarith only[f14,f26_1,f43,f7]
  ·linarith only[f14,f19,f26_1,f43,f7]
  ·linarith only[f19_1,f26,f26_1,f43,f6,f7]
  ·linarith only[f14,f19,f26,f26_1,f43,f6,f7]
  ·linarith only[bad,f10,f14,f15,f19_1,f26,f33,f43,f4_1,f5,f6_1,f9]
  ·obtain f42|f42|f42|f42|f42|f42|f42|f42:=f42
   ·linarith only[f26_1,f42]
   ·linarith only[f19,f26,f42,f6,f7]
   ·linarith only[f14,f26_1,f42,f7]
   ·linarith only[f14,f19,f26_1,f42,f7]
   ·linarith only[f19_1,f26,f26_1,f42,f6,f7]
   ·linarith only[f14,f19,f26,f26_1,f42,f6,f7]
   ·linarith only[bad,f10,f14,f15,f19_1,f26,f42,f4_1,f5,f6_1,f9]
   ·obtain h89|h89:=lt_or_ge x4 1
    ·linarith only[f19,f26,f32_1,f6,f7,h89]
    ·linarith only[bad,f10,f14,f15,f16,f19_1,f26,f32,f4_1,f6_1,f9,h89]
theorem bpSdeep2k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  258142*((8*a+20*ρ-8*τ))+1934864*(H)-158310*(y)-1934845*(τ)+2633227*(ucQ76 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))+4130270:=by
 have hL:=bpLdeep2k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep1 s dv info lev)
 linarith only[hL]
theorem bpLdeep2k2 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) (hh:bpHdeep2 H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ) :
 0 ≤ 1934864*H+2065136*a+107903*i+22467*m-1906817*x0-728414*xA+2633227*xC-158310*y+5162840*ρ-3999981*τ:=by
 obtain ⟨_,_,⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f36,f36_1⟩,_,_,⟨f110,f110_1⟩,⟨f111,_⟩,f112,_,⟨_,f114_1⟩,_,_,_,_,_,_,_,⟨_,g2_1⟩,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1934864*H-2065136*a-107903*i-22467*m+1906817*x0+728414*xA-2633227*xC+158310*y-5162840*ρ+3999981*τ-1 := by clear * - bad0;omega
 obtain f21|f21|f21|f21:=f21
 ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f22|f22:=f22
   ·linarith only[f21,f22]
   ·obtain h1|h1:=lt_or_ge t 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[bad,f10,f13,f15,f20_1,f21,f22,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,h1]
    ·obtain h2|h2:=lt_or_ge x1 1
     ·obtain h3|h3:=lt_or_ge x2 1
      ·linarith only[f36_1,h1,h3]
      ·linarith only[bad,f10,f15,f20_1,f21,f22,f27,f36,f4_1,f6_1,f9,g2_1,h2,h3]
     ·obtain h4|h4:=lt_or_ge t 2
      ·obtain h5|h5:=lt_or_ge x2 1
       ·linarith only[f36_1,h1,h5]
       ·linarith only[f36,h4,h5]
      ·obtain h6|h6:=lt_or_ge x1 2
       ·linarith only[bad,f10,f15,f20_1,f21,f22,f27,f3_1,f6_1,f9,g2_1,h4,h6]
       ·obtain h7|h7:=lt_or_ge t 3
        ·linarith only[bad,f10,f111,f13,f15,f19,f21,f22,f27,f3_1,f9,h6,h7]
        ·obtain h8|h8:=lt_or_ge x1 3
         ·linarith only[bad,f10,f15,f20_1,f21,f22,f27,f3_1,f6_1,f9,g2_1,h7,h8]
         ·obtain h9|h9:=lt_or_ge t 4
          ·linarith only[bad,f10,f111,f13,f15,f19,f21,f22,f27,f3_1,f9,h8,h9]
          ·obtain h10|h10:=lt_or_ge x1 4
           ·linarith only[bad,f10,f15,f20_1,f21,f22,f27,f3_1,f6_1,f9,g2_1,h10,h9]
           ·obtain h11|h11:=lt_or_ge t 5
            ·linarith only[bad,f10,f111,f13,f15,f19,f21,f22,f27,f3_1,f9,h10,h11]
            ·obtain h12|h12:=lt_or_ge x1 5
             ·linarith only[bad,f10,f15,f20_1,f21,f22,f27,f3_1,f6_1,f9,g2_1,h11,h12]
             ·linarith only[bad,f10,f13,f15,f20_1,f21,f22,f27,f3_1,f4_1,f9,h12]
  ·linarith only[f20,f21]
 ·obtain h13|h13:=lt_or_ge x2 1
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·linarith only[bad,f10,f114_1,f13,f15,f19,f20,f21,f27,f5,f6,f9,h13]
   ·linarith only[f13,f20_1,f36_1,f6,f7,h13]
  ·obtain h14|h14:=lt_or_ge ρ 1
   ·obtain h15|h15:=lt_or_ge x3 1
    ·linarith only[bad,f10,f110_1,f15,f19_1,f21,f27,f36,f4_1,f5,f6_1,f9,h13,h15]
    ·obtain h16|h16:=lt_or_ge x1 1
     ·linarith only[f110,f14,g2_1,h14,h15,h16]
     ·obtain h17|h17:=lt_or_ge x2 2
      ·linarith only[f110,f19,f21,f36_1,f6,h14,h15,h17]
      ·linarith only[bad,f10,f110,f16,f19_1,f21,f27,f36,f3_1,f4_1,f6_1,f9,h15,h16,h17]
   ·obtain f17|f17|f17:=f17
    ·obtain h18|h18:=lt_or_ge x3 2
     ·linarith only[bad,f10,f110_1,f15,f19_1,f27,f36,f4_1,f5,f6_1,f9,h13,h14,h18]
     ·linarith only[f110,f17,h18]
    ·obtain h19|h19:=lt_or_ge x3 3
     ·linarith only[f110_1,f17,h19]
     ·linarith only[bad,f10,f110,f16,f19_1,f21,f27,f36,f4_1,f5,f6_1,f9,h13,h19]
    ·linarith only[bad,f10,f17,f19_1,f21,f27,f36,f4_1,f5,f6_1,f9,h13,h14]
 ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f22|f22:=f22
   ·linarith only[f20,f22]
   ·obtain h20|h20:=lt_or_ge t 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,h20]
    ·obtain h21|h21:=lt_or_ge x1 1
     ·obtain h22|h22:=lt_or_ge x2 1
      ·linarith only[f36_1,h20,h22]
      ·linarith only[bad,f10,f112,f15,f20_1,f21,f27,f3,f36,f4_1,f6_1,f9,h21,h22]
     ·obtain h23|h23:=lt_or_ge t 2
      ·obtain h24|h24:=lt_or_ge x2 1
       ·linarith only[f36_1,h20,h24]
       ·linarith only[f36,h23,h24]
      ·obtain h25|h25:=lt_or_ge x1 2
       ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3_1,f6_1,f9,g2_1,h23,h25]
       ·obtain h26|h26:=lt_or_ge t 3
        ·linarith only[bad,f10,f111,f13,f15,f19,f20,f22,f27,f3_1,f9,h25,h26]
        ·obtain h27|h27:=lt_or_ge x1 3
         ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3_1,f6_1,f9,g2_1,h26,h27]
         ·obtain h28|h28:=lt_or_ge t 4
          ·linarith only[bad,f10,f111,f13,f15,f19,f20,f22,f27,f3_1,f9,h27,h28]
          ·obtain h29|h29:=lt_or_ge x1 4
           ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3_1,f6_1,f9,g2_1,h28,h29]
           ·obtain h30|h30:=lt_or_ge t 5
            ·linarith only[bad,f10,f111,f13,f15,f19,f20,f22,f27,f3_1,f9,h29,h30]
            ·obtain h31|h31:=lt_or_ge x1 5
             ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3_1,f6_1,f9,g2_1,h30,h31]
             ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f27,f3_1,f4_1,f9,h31]
  ·obtain h32|h32:=lt_or_ge x2 1
   ·linarith only[f13,f20_1,f36_1,f6,f7,h32]
   ·obtain h33|h33:=lt_or_ge x3 1
    ·linarith only[f110_1,f20,h33]
    ·linarith only[bad,f10,f110,f13,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h32,h33]
 ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f22|f22:=f22
   ·linarith only[f20,f22]
   ·obtain h34|h34:=lt_or_ge t 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,h34]
    ·obtain h35|h35:=lt_or_ge x1 1
     ·obtain h36|h36:=lt_or_ge x2 1
      ·linarith only[f36_1,h34,h36]
      ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3,f36,f4_1,f6_1,f9,h35,h36]
     ·obtain h37|h37:=lt_or_ge t 2
      ·obtain h38|h38:=lt_or_ge x2 1
       ·linarith only[f36_1,h34,h38]
       ·linarith only[f36,h37,h38]
      ·obtain h39|h39:=lt_or_ge x1 2
       ·linarith only[bad,f10,f112,f15,f20_1,f21,f27,f3_1,f6_1,f9,g2_1,h37,h39]
       ·obtain h40|h40:=lt_or_ge t 3
        ·linarith only[bad,f10,f111,f112,f13,f15,f19,f21,f27,f3_1,f9,h39,h40]
        ·linarith only[bad,f10,f112,f13,f15,f20_1,f21,f27,f4_1,f6_1,f9,h40]
  ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f27,f4_1,f5,f9]
theorem bpSdeep2k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  258142*((8*a+20*ρ-8*τ))+1934864*(H)-158310*(y)-1934845*(τ)+2633227*(ucQ76 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))-728414*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bpLdeep2k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep2 s dv info lev)
 linarith only[hL]
theorem bpLdeep2k3 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHdeep3 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0 ≤ 1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633227*xC-158310*y+5162840*ρ-3999981*τ-393693:=by
 obtain ⟨_,_,_,⟨f6,f6_1⟩,_,f9,f10,_,f13,f14,f15,f16,⟨f19,f19_1⟩,_,⟨f22,f22_1⟩,⟨f25,f25_1⟩,_,_,_,_,_,_,_,_,_,_,_,_,⟨g1,_⟩,_,_,_,_,⟨_,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633227*xC+158310*y-5162840*ρ+3999981*τ+393692 := by clear * - bad0;omega
 obtain h1|h1:=lt_or_ge x2 1
 ·linarith only[f13,f19,f22,f25_1,f6,h1]
 ·linarith only[bad,f10,f14,f15,f16,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,h1]
theorem bpSdeep2k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  258142*((8*a+20*ρ-8*τ))+1934864*(H)-158310*(y)-1934845*(τ)+2633227*(ucQ76 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))-393693:=by
 have hL:=bpLdeep2k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep3 s dv info lev)
 linarith only[hL]
theorem bpLdeep2k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633227*xC-158310*y+5162840*ρ-3999981*τ:=by
 obtain ⟨_,_,_,⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,_,f24,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f37,f37_1⟩,_,_,_,f44,f45,f97,_,_,⟨f111,_⟩,_,_,⟨_,f114_1⟩,_,_,_,_,⟨gC,_⟩,_,⟨g2,g2_1⟩,_,_,_,_,_,⟨g8,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633227*xC+158310*y-5162840*ρ+3999981*τ-1 := by clear * - bad0;omega
 obtain f31|f31|f31:=f31
 ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
  ·obtain h1|h1:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f19,f44,f5,f6,f9,h1]
   ·linarith only[bad,f10,f13,f15,f31,f44,f4_1,f5,f6_1,f9,h1]
  ·linarith only[f13,f19,f44,f6,f7]
  ·obtain h2|h2:=lt_or_ge t 1
   ·obtain h3|h3:=lt_or_ge x6 0
    ·linarith only[f13,f14,f19,f35_1,f44,f6,f7,h3]
    ·linarith only[bad,f10,f13,f15,f35,f5,f6,f7,f9,g9,gC,h2,h3]
   ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
    ·linarith only[bad,f10,f15,f19_1,f24,f31,f4_1,f5,f6_1,f9,h2]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f15,f19_1,f20,f31,f4_1,f5,f6_1,f9,h2]
     ·obtain h4|h4:=lt_or_ge x5 1
      ·linarith only[f34_1,h2,h4]
      ·linarith only[bad,f10,f15,f20,f24,f34,f44,f4_1,f6_1,f8,f9,h4]
    ·linarith only[bad,f10,f14,f15,f19_1,f24,f31,f44,f6_1,f9,h2]
    ·linarith only[f14,f24,f44,f8]
  ·linarith only[f14,f19,f44,f7,f8]
  ·linarith only[f13,f19_1,f44,f6,f7,f8]
  ·linarith only[f13,f14,f19,f44,f6,f7,f8]
  ·obtain f20|f20:=f20
   ·obtain h5|h5:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f14,f15,f19,f20,f5,f6,f9,h5]
    ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f5,f6_1,f9,h5]
   ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
    ·obtain h6|h6:=lt_or_ge t 1
     ·linarith only[bad,f10,f13,f15,f19,f31,f45,f5,f6,f9,h6]
     ·linarith only[bad,f10,f15,f20,f31,f45,f4_1,f5,f6_1,f9,h6]
    ·linarith only[f13,f19,f45,f6,f7]
    ·obtain h7|h7:=lt_or_ge t 1
     ·linarith only[bad,f10,f13,f15,f20,f44,f5,f6,f9,g9,gC,h7]
     ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
      ·linarith only[bad,f10,f15,f20,f24,f31,f4_1,f5,f6_1,f9,h7]
      ·obtain h8|h8:=lt_or_ge x5 1
       ·linarith only[f34_1,h7,h8]
       ·linarith only[bad,f10,f15,f20,f24,f34,f45,f4_1,f6_1,f8,f9,h8]
      ·linarith only[bad,f10,f14,f15,f20,f24,f31,f45,f6_1,f9,h7]
      ·linarith only[f14,f24,f45,f8]
    ·linarith only[f14,f19,f45,f7,f8]
    ·linarith only[f13,f20,f45,f6,f7,f8]
    ·linarith only[f13,f14,f44,f45,f6,f7,f8]
    ·obtain h9|h9:=lt_or_ge x7 0
     ·linarith only[f37_1,f45,h9]
     ·obtain h10|h10:=lt_or_ge a 3
      ·obtain h11|h11:=lt_or_ge x1 1
       ·obtain h12|h12:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f15,f20,f44,f5,f6,f9,g9,gC,h12]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f14,f15,f20,f24,f4_1,f6_1,f9,g2_1,h11,h12]
         ·obtain h13|h13:=lt_or_ge x4 0
          ·linarith only[bad,f10,f15,f20,f24,f3,f33_1,f44,f4_1,f6_1,f9,h11,h13]
          ·obtain h14|h14:=lt_or_ge x5 1
           ·linarith only[f34_1,h12,h14]
           ·linarith only[bad,f10,f15,f20,f24,f33,f34,f4_1,f6_1,f9,g2_1,h11,h13,h14]
         ·linarith only[bad,f10,f14,f15,f20,f24,f3,f35,f45,f6_1,f9,h11,h12]
         ·linarith only[f14,f24,f8,h10]
       ·obtain h15|h15:=lt_or_ge x4 0
        ·linarith only[bad,f10,f16,f19,f31,f33_1,f35,f3_1,f45,f6_1,f9,h10,h11,h15]
        ·linarith only[bad,f10,f13,f15,f20,f31,f33,f3_1,f9,h10,h11,h15]
      ·obtain h16|h16:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,h10,h16]
       ·obtain h17|h17:=lt_or_ge x4 0
        ·obtain h18|h18:=lt_or_ge xC 1
         ·linarith only[f14,f16,f19,f33_1,h10,h17,h18]
         ·obtain h19|h19:=lt_or_ge x2 2
          ·linarith only[f11_1,f14,f19,f33_1,h10,h17,h19]
          ·linarith only[bad,f10,f11,f13,f16,f20,f31,f44,f4_1,f6_1,f9,h19]
        ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
         ·linarith only[bad,f10,f15,f20,f31,f4_1,f6_1,f9,f97,h10,h16]
         ·linarith only[bad,f10,f13,f16,f20,f31,f33,f4_1,f9,f97,h17]
         ·linarith only[f97,h16]
         ·linarith only[bad,f10,f15,f16,f20,f31,f33,f4_1,f6_1,f9,f97,h17]
         ·obtain h20|h20:=lt_or_ge x6 1
          ·linarith only[f33,f35_1,h16,h17,h20]
          ·obtain h21|h21:=lt_or_ge τ 2
           ·linarith only[bad,f10,f15,f20,f31,f3_1,f6_1,f9,g2_1,h10,h16,h21]
           ·linarith only[bad,f10,f16,f20,f33,f3_1,f6_1,f9,f97,g2_1,h16,h17,h21]
         ·obtain h22|h22:=lt_or_ge t 3
          ·linarith only[f13,f6,f97,h22]
          ·linarith only[bad,f10,f15,f16,f20,f31,f4_1,f6_1,f9,f97,h22]
         ·linarith only[bad,f10,f13,f16,f20,f33,f4_1,f6_1,f9,f97,h16,h17]
         ·linarith only[bad,f10,f14,f15,f19,f31,f4_1,f9,f97,h10]
         ·linarith only[f19,f97]
         ·linarith only[f20,f97]
    ·obtain h23|h23:=lt_or_ge x6 0
     ·linarith only[f35_1,f44,h23]
     ·obtain h24|h24:=lt_or_ge a 3
      ·obtain h25|h25:=lt_or_ge x1 1
       ·obtain h26|h26:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f15,f20,f44,f5,f6,f9,g9,gC,h26]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f15,f20,f24,f31,f4_1,f5,f6_1,f9,h26]
         ·obtain h27|h27:=lt_or_ge x4 0
          ·linarith only[bad,f10,f15,f20,f24,f33_1,f35,f4_1,f6_1,f9,g2_1,h23,h25,h27]
          ·obtain h28|h28:=lt_or_ge x5 1
           ·linarith only[f34_1,h26,h28]
           ·linarith only[bad,f10,f15,f20,f24,f33,f34,f4_1,f6_1,f9,g2_1,h25,h27,h28]
         ·linarith only[bad,f10,f14,f15,f20,f24,f3,f44,f6_1,f9,h25,h26]
         ·linarith only[f14,f24,f8,h24]
       ·obtain h29|h29:=lt_or_ge x4 0
        ·linarith only[bad,f10,f16,f19,f31,f33_1,f3_1,f44,f6_1,f9,h24,h25,h29]
        ·linarith only[bad,f10,f13,f15,f20,f31,f33,f3_1,f9,h24,h25,h29]
      ·obtain h30|h30:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,h24,h30]
       ·obtain h31|h31:=lt_or_ge x4 0
        ·obtain h32|h32:=lt_or_ge xC 1
         ·linarith only[f14,f16,f19,f33_1,h24,h31,h32]
         ·obtain h33|h33:=lt_or_ge x2 2
          ·linarith only[f11_1,f14,f19,f33_1,h24,h31,h33]
          ·linarith only[bad,f10,f11,f13,f16,f20,f31,f35,f4_1,f6_1,f9,h23,h33]
        ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
         ·linarith only[bad,f10,f15,f20,f31,f4_1,f6_1,f9,f97,h24,h30]
         ·linarith only[bad,f10,f13,f16,f20,f31,f33,f4_1,f9,f97,h31]
         ·linarith only[f97,h30]
         ·linarith only[bad,f10,f15,f16,f20,f31,f33,f4_1,f6_1,f9,f97,h31]
         ·obtain h34|h34:=lt_or_ge x6 1
          ·linarith only[f33,f35_1,h30,h31,h34]
          ·obtain h35|h35:=lt_or_ge x7 1
           ·linarith only[f45,h34,h35]
           ·linarith only[bad,f10,f15,f20,f31,f35,f37,f3_1,f6_1,f9,f97,g2_1,h30,h35]
         ·obtain h36|h36:=lt_or_ge t 3
          ·linarith only[f13,f6,f97,h36]
          ·linarith only[bad,f10,f15,f16,f20,f31,f4_1,f6_1,f9,f97,h36]
         ·linarith only[bad,f10,f13,f16,f20,f33,f4_1,f6_1,f9,f97,h30,h31]
         ·linarith only[bad,f10,f14,f15,f19,f31,f4_1,f9,f97,h24]
         ·linarith only[f19,f97]
         ·linarith only[f20,f97]
  ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
   ·obtain h37|h37:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f14,f15,f19,f45,f5,f6,f9,h37]
    ·linarith only[bad,f10,f13,f15,f31,f45,f4_1,f5,f6_1,f9,h37]
   ·linarith only[f13,f19,f45,f6,f7]
   ·obtain h38|h38:=lt_or_ge t 1
    ·obtain h39|h39:=lt_or_ge τ 1
     ·linarith only[bad,f10,f13,f14,f15,f19,f5,f6,f9,h38,h39]
     ·linarith only[f14,f45,f7,h39]
    ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
     ·linarith only[bad,f10,f15,f19_1,f24,f31,f4_1,f5,f6_1,f9,h38]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f10,f15,f19_1,f20,f31,f4_1,f5,f6_1,f9,h38]
      ·obtain h40|h40:=lt_or_ge x5 1
       ·linarith only[f34_1,h38,h40]
       ·linarith only[bad,f10,f15,f20,f24,f34,f45,f4_1,f6_1,f8,f9,h40]
     ·linarith only[bad,f10,f14,f15,f19_1,f24,f31,f45,f6_1,f9,h38]
     ·linarith only[f14,f24,f45,f8]
   ·linarith only[f14,f19,f45,f7,f8]
   ·linarith only[f13,f19_1,f45,f6,f7,f8]
   ·linarith only[f13,f14,f19,f45,f6,f7,f8]
   ·obtain f20|f20:=f20
    ·obtain h41|h41:=lt_or_ge t 1
     ·linarith only[bad,f10,f13,f14,f15,f19,f20,f5,f6,f9,h41]
     ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f5,f6_1,f9,h41]
    ·obtain h42|h42:=lt_or_ge x7 0
     ·linarith only[f37_1,f45,h42]
     ·obtain h43|h43:=lt_or_ge a 3
      ·obtain h44|h44:=lt_or_ge x1 1
       ·obtain h45|h45:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f14,f15,f19,f35,f37,f5,f6,f9,h42,h45]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f14,f15,f20,f24,f4_1,f6_1,f9,g2_1,h44,h45]
         ·obtain h46|h46:=lt_or_ge x4 0
          ·linarith only[bad,f10,f15,f20,f24,f3,f33_1,f35,f45,f4_1,f6_1,f9,h44,h46]
          ·obtain h47|h47:=lt_or_ge x5 1
           ·linarith only[f34_1,h45,h47]
           ·linarith only[bad,f10,f15,f20,f24,f33,f34,f4_1,f6_1,f9,g2_1,h44,h46,h47]
         ·linarith only[bad,f10,f14,f15,f20,f24,f3,f35,f45,f6_1,f9,h44,h45]
         ·linarith only[f14,f24,f8,h43]
       ·obtain h48|h48:=lt_or_ge x4 0
        ·linarith only[bad,f10,f16,f19,f31,f33_1,f35,f37,f3_1,f6_1,f9,h42,h43,h44,h48]
        ·linarith only[bad,f10,f13,f15,f20,f31,f33,f3_1,f9,h43,h44,h48]
      ·obtain h49|h49:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,h43,h49]
       ·obtain h50|h50:=lt_or_ge x4 0
        ·obtain h51|h51:=lt_or_ge xC 1
         ·linarith only[f14,f16,f19,f33_1,h43,h50,h51]
         ·obtain h52|h52:=lt_or_ge x2 2
          ·linarith only[f11_1,f14,f19,f33_1,h43,h50,h52]
          ·linarith only[bad,f10,f11,f13,f16,f20,f31,f35,f45,f4_1,f6_1,f9,h52]
        ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
         ·linarith only[bad,f10,f15,f20,f31,f4_1,f6_1,f9,f97,h43,h49]
         ·linarith only[bad,f10,f13,f16,f20,f31,f33,f4_1,f9,f97,h50]
         ·linarith only[f97,h49]
         ·linarith only[bad,f10,f15,f16,f20,f31,f33,f4_1,f6_1,f9,f97,h50]
         ·obtain h53|h53:=lt_or_ge x7 1
          ·obtain h54|h54:=lt_or_ge τ 2
           ·linarith only[f19,f31,f37_1,f44,f6,h43,h49,h53,h54]
           ·linarith only[bad,f10,f16,f20,f33,f3_1,f6_1,f9,f97,g2_1,h49,h50,h54]
          ·linarith only[bad,f10,f15,f20,f31,f35,f37,f3_1,f6_1,f9,f97,g2_1,h49,h53]
         ·obtain h55|h55:=lt_or_ge t 3
          ·linarith only[f13,f6,f97,h55]
          ·linarith only[bad,f10,f15,f16,f20,f31,f4_1,f6_1,f9,f97,h55]
         ·linarith only[bad,f10,f13,f16,f20,f33,f4_1,f6_1,f9,f97,h49,h50]
         ·linarith only[bad,f10,f14,f15,f19,f31,f4_1,f9,f97,h43]
         ·linarith only[f19,f97]
         ·linarith only[f20,f97]
   ·obtain h56|h56:=lt_or_ge t 1
    ·obtain h57|h57:=lt_or_ge x3 1
     ·obtain h58|h58:=lt_or_ge x4 (-1)
      ·obtain h59|h59:=lt_or_ge xC 1
       ·linarith only[f14,f16,f19,f33_1,f7,h58,h59]
       ·obtain h60|h60:=lt_or_ge τ 3
        ·linarith only[f14,f19,f33_1,f7,h58,h60]
        ·linarith only[f12_1,f19,f31,f6,h56,h57,h60]
      ·obtain h61|h61:=lt_or_ge x7 0
       ·linarith only[f13,f19,f33,f44,f45,f6,f7,h58,h61]
       ·linarith only[bad,f10,f13,f15,f35,f37,f5,f6,f7,f9,g9,gC,h56,h61]
     ·obtain h62|h62:=lt_or_ge x2 3
      ·obtain f17|f17|f17:=f17
       ·linarith only[bad,f10,f12,f13,f16,f17,f5,f6,f7,f9,h56,h57]
       ·linarith only[f11_1,f17,h62]
       ·linarith only[bad,f10,f11_1,f12,f13,f17,f5,f6,f7,f9,h56,h57,h62]
      ·obtain h63|h63:=lt_or_ge x7 (-2)
       ·obtain f18|f18|f18:=f18
        ·linarith only[f13,f14,f18,f19,f44,f45,f6,f7,h63]
        ·linarith only[bad,f10,f13,f14,f16,f18,f19,f5,f6,f9,h56]
        ·linarith only[bad,f10,f13,f14,f18,f19,f44,f45,f5,f6,f9,h56,h63]
       ·linarith only[bad,f10,f11,f13,f16,f35,f37,f5,f6,f7,f9,h56,h62,h63]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f15,f19_1,f20,f31,f4_1,f5,f6_1,f9,h56]
     ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
      ·linarith only[bad,f10,f14,f15,f20,f24,f31,f4_1,f6_1,f9,h56]
      ·obtain h64|h64:=lt_or_ge x5 1
       ·linarith only[f34_1,h56,h64]
       ·obtain h65|h65:=lt_or_ge x1 1
        ·linarith only[bad,f10,f15,f16,f20,f24,f34,f4_1,f6_1,f9,g2_1,h64,h65]
        ·obtain h66|h66:=lt_or_ge x4 0
         ·obtain h67|h67:=lt_or_ge xC 1
          ·linarith only[f16,f19,f24,f33_1,g2,h65,h66,h67]
          ·obtain h68|h68:=lt_or_ge x2 2
           ·linarith only[f11_1,f19,f24,f33_1,g2,h65,h66,h68]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,h68]
            ·linarith only[bad,f10,f16,f17,f20,f31,f34,f3_1,f4_1,f6_1,f9,h64,h65]
            ·linarith only[bad,f10,f11,f17,f20,f31,f34,f3_1,f4_1,f6_1,f9,h64,h65,h68]
         ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
          ·linarith only[bad,f10,f15,f20,f31,f34,f3_1,f4_1,f6_1,f9,f97,h64,h65]
          ·linarith only[bad,f10,f13,f16,f20,f31,f33,f4_1,f9,f97,h66]
          ·linarith only[f34,f97,h64]
          ·linarith only[bad,f10,f15,f16,f20,f31,f33,f4_1,f6_1,f9,f97,h66]
          ·obtain h69|h69:=lt_or_ge x7 1
           ·linarith only[f33,f34,f44,f45,h64,h66,h69]
           ·linarith only[bad,f10,f15,f19,f31,f34,f35,f37,f3_1,f6_1,f9,f97,h64,h65,h69]
          ·obtain h70|h70:=lt_or_ge t 3
           ·linarith only[f13,f6,f97,h70]
           ·linarith only[bad,f10,f15,f16,f20,f31,f4_1,f6_1,f9,f97,h70]
          ·linarith only[bad,f10,f13,f16,f20,f33,f34,f4_1,f6_1,f9,f97,h64,h66]
          ·linarith only[bad,f10,f15,f19,f24,f31,f3_1,f4_1,f9,f97,h65]
          ·linarith only[f19,f97]
          ·linarith only[f20,f97]
      ·obtain h71|h71:=lt_or_ge x5 1
       ·linarith only[f34_1,h56,h71]
       ·linarith only[bad,f10,f14,f15,f16,f20,f24,f31,f34,f6_1,f9,h71]
      ·linarith only[bad,f10,f14,f15,f19,f24,f31,f4_1,f9,g9,gC]
 ·obtain f20|f20:=f20
  ·obtain h72|h72:=lt_or_ge x5 1
   ·linarith only[bad,f10,f111,f114_1,f13,f14,f15,f19,f20,f5,f9,h72]
   ·obtain h73|h73:=lt_or_ge x7 1
    ·linarith only[bad,f10,f15,f19,f20,f31,f34,f5,f6_1,f9,g8_1,h72,h73]
    ·obtain h74|h74:=lt_or_ge x3 0
     ·obtain h75|h75:=lt_or_ge x4 2
      ·linarith only[f12_1,f19,f31,f33_1,f34,f6_1,f8,h72,h74,h75]
      ·obtain h76|h76:=lt_or_ge x5 2
       ·linarith only[f12_1,f13,f33,f34_1,f6,f8,h74,h75,h76]
       ·obtain h77|h77:=lt_or_ge x7 2
        ·linarith only[f33,f34,g8_1,h75,h76,h77]
        ·obtain h78|h78:=lt_or_ge ρ (-2)
         ·obtain h79|h79:=lt_or_ge x3 (-1)
          ·obtain h80|h80:=lt_or_ge x1 4
           ·linarith only[f13,f19_1,f31,f8,g2_1,h78,h80]
           ·obtain h81|h81:=lt_or_ge x5 3
            ·linarith only[f13,f19,f31,f34_1,f6,f8,h78,h81]
            ·linarith only[bad,f10,f13,f15,f19_1,f31,f34,f4_1,f6_1,f8,f9,h81]
          ·linarith only[f12,h78,h79]
         ·linarith only[bad,f10,f15,f19_1,f20,f31,f34,f4_1,f6_1,f9,h76,h78]
     ·linarith only[bad,f10,f12,f15,f19_1,f20,f34,f4_1,f6_1,f9,g8,h72,h73,h74]
  ·obtain h82|h82:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f19,f31,f5,f6,f9,h82]
   ·obtain h83|h83:=lt_or_ge x1 1
    ·linarith only[bad,f10,f15,f20,f3,f31,f4_1,f6_1,f8,f9,h82,h83]
    ·obtain h84|h84:=lt_or_ge t 2
     ·linarith only[bad,f10,f111,f13,f15,f19,f31,f3_1,f9,g9,gC,h83,h84]
     ·obtain h85|h85:=lt_or_ge x1 2
      ·linarith only[bad,f10,f15,f20,f31,f3_1,f6_1,f9,g2_1,g9,gC,h84,h85]
      ·obtain h86|h86:=lt_or_ge t 3
       ·linarith only[bad,f10,f111,f13,f15,f19,f31,f3_1,f9,g9,gC,h85,h86]
       ·obtain h87|h87:=lt_or_ge x1 3
        ·linarith only[bad,f10,f15,f20,f31,f3_1,f6_1,f9,g2_1,g9,gC,h86,h87]
        ·obtain h88|h88:=lt_or_ge t 4
         ·linarith only[bad,f10,f111,f13,f15,f19,f31,f3_1,f9,g9,gC,h87,h88]
         ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f8,f9,h88]
 ·obtain f20|f20:=f20
  ·obtain h89|h89:=lt_or_ge x5 1
   ·linarith only[bad,f10,f111,f114_1,f13,f14,f15,f19,f20,f5,f9,h89]
   ·obtain h90|h90:=lt_or_ge x3 0
    ·obtain h91|h91:=lt_or_ge x4 2
     ·linarith only[f12_1,f31,f33_1,f8,h90,h91]
     ·linarith only[bad,f10,f13,f15,f19_1,f31,f33,f4_1,f8,f9,h91]
    ·linarith only[bad,f10,f12,f15,f19_1,f20,f34,f4_1,f5,f6_1,f9,h89,h90]
  ·obtain h92|h92:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f31,f5,f6,f9,g9,gC,h92]
   ·obtain h93|h93:=lt_or_ge x1 1
    ·linarith only[bad,f10,f15,f20,f3,f31,f4_1,f6_1,f9,g9,gC,h92,h93]
    ·linarith only[bad,f10,f13,f15,f20,f31,f3_1,f4_1,f9,g9,gC,h93]
theorem bpSdeep2k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  258142*((8*a+20*ρ-8*τ))+1934864*(H)-158310*(y)-1934845*(τ)+2633227*(ucQ76 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))+0:=by
 have hL:=bpLdeep2k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep4 s dv info lev)
 linarith only[hL]
theorem bpCdeep2 {j:ℕ} (lev:2≤j) :
 uAC676 ⟨258142,1934864,0,-158310,-1934845,2633227,0⟩ bpRdeep2 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=bpSdeep2k0 s div info lev
  norm_num [bpRdeep2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSdeep2k1 s div info lev
  norm_num [bpRdeep2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSdeep2k2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bpRdeep2,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bpSdeep2k3 s div info lev
  norm_num [bpRdeep2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSdeep2k4 s div info lev
  norm_num [bpRdeep2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEdeep2 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:bpRdeep2.total
  ((⟨258142,1934864,0,-158310,-1934845,2633227,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRdeep2
   3999980 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRdeep2,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def bpRdeep3 : Rate:=⟨5093669,2177929,393693,314632,5679,728414,426875⟩
theorem bpLdeep3k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 2441952*H+1558048*a+5679*i+426875*m-314632*x0+3220957*xC-305243*y+3895120*ρ-3999982*τ+5093669:=by
 obtain ⟨_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,_,f23,⟨f27,f27_1⟩,_,⟨f29,f29_1⟩,_,_,_,f36,f37,f97,_,⟨_,f110_1⟩,⟨f111,_⟩,f112,⟨f113,f113_1⟩,⟨f114,f114_1⟩,_,f108,_,_,_,⟨g1,g1_1⟩,_,_,_,⟨g5,_⟩,_,_,_,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2441952*H-1558048*a-5679*i-426875*m+314632*x0-3220957*xC+305243*y-3895120*ρ+3999982*τ-5093670 := by clear * - bad0;omega
 obtain f23|f23|f23:=f23
 ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·linarith only[bad,f10,f13,f14,f15,f20_1,f23,f4_1,f9]
  ·linarith only[f20,f23]
 ·obtain f36|f36|f36|f36|f36|f36|f36|f36:=f36
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f4_1,f5,f9]
  ·linarith only[f13,f19,f36,f6,f7]
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f5,f7,f9]
  ·linarith only[f112,f19,f23,f36,f7]
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f5,f6,f7,f9]
  ·linarith only[f112,f13,f19,f23,f36,f6,f7]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f13,f19,f37,f6,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f7,f9]
   ·linarith only[f112,f19,f23,f37,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f6,f7,f9]
   ·linarith only[f112,f13,f23,f36,f37,f6,f7]
   ·obtain h1|h1:=lt_or_ge x4 0
    ·linarith only[f29_1,f37,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f27,f37,f5,f6,f9,h2]
     ·obtain h3|h3:=lt_or_ge x8 2
      ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f4_1,f6_1,f9,g1_1,h2,h3]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h3]
       ·obtain h4|h4:=lt_or_ge ρ 0
        ·obtain h5|h5:=lt_or_ge x2 0
         ·obtain h6|h6:=lt_or_ge x6 2
          ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f19,f21,f4_1,f6,f9,h5,h6]
          ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h6]
         ·linarith only[f12,h4,h5]
        ·obtain f17|f17|f17:=f17
         ·obtain h7|h7:=lt_or_ge x1 2
          ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f4,f9,g1,h3,h4,h7]
          ·linarith only[f11,f17,h7]
         ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f27,f37,f4_1,f6_1,f9]
         ·linarith only[bad,f10,f114,f13,f17,f19_1,f36,f6_1,f9,g1,h2,h3,h4]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h3]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4,f9,g1,h3]
   ·obtain h8|h8:=lt_or_ge x3 0
    ·linarith only[f27_1,f36,h8]
    ·obtain h9|h9:=lt_or_ge x6 1
     ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f36,f5,f6,f9,h9]
     ·obtain h10|h10:=lt_or_ge x8 2
      ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f4_1,f6_1,f9,g1_1,h10,h9]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h10]
       ·obtain h11|h11:=lt_or_ge ρ 0
        ·obtain h12|h12:=lt_or_ge x2 0
         ·obtain h13|h13:=lt_or_ge x6 2
          ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f19,f21,f4_1,f6,f9,h12,h13]
          ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h13]
         ·linarith only[f12,h11,h12]
        ·obtain f17|f17|f17:=f17
         ·obtain h14|h14:=lt_or_ge x1 2
          ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f4,f9,g1,h10,h11,h14]
          ·linarith only[f11,f17,h14]
         ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f36,f4_1,f6_1,f9]
         ·linarith only[bad,f10,f114,f13,f17,f19_1,f36,f6_1,f9,g1,h10,h11,h9]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h10]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4,f9,g1,h10]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f13,f19,f37,f6,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f7,f9]
   ·linarith only[f112,f19,f23,f37,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f6,f7,f9]
   ·linarith only[f112,f13,f19,f23,f37,f6,f7]
   ·obtain h15|h15:=lt_or_ge x4 0
    ·linarith only[f29_1,f37,h15]
    ·obtain h16|h16:=lt_or_ge x6 1
     ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f27,f29,f5,f6,f9,h15,h16]
     ·obtain h17|h17:=lt_or_ge x8 2
      ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f4_1,f6_1,f9,g1_1,h16,h17]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h17]
       ·obtain h18|h18:=lt_or_ge ρ 0
        ·obtain h19|h19:=lt_or_ge x2 0
         ·obtain h20|h20:=lt_or_ge x6 2
          ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f19,f21,f4_1,f6,f9,h19,h20]
          ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h20]
         ·linarith only[f12,h18,h19]
        ·obtain f17|f17|f17:=f17
         ·obtain h21|h21:=lt_or_ge x1 2
          ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f4,f9,g1,h17,h18,h21]
          ·linarith only[f11,f17,h21]
         ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f27,f37,f4_1,f6_1,f9]
         ·linarith only[bad,f10,f114,f13,f17,f19_1,f27,f37,f6_1,f9,g1,h16,h17,h18]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h17]
       ·linarith only[bad,f10,f114,f13,f15,f19_1,f21,f23,f6_1,f9,g1,h16,h17]
   ·obtain h22|h22:=lt_or_ge t 1
    ·obtain h23|h23:=lt_or_ge x4 0
     ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·linarith only[f13,f19,f20,f23,f36,f37,f6,f7,h23]
      ·obtain f17|f17|f17:=f17
       ·linarith only[f13,f17,f20_1,f23,f36,f37,f6,f7,h23]
       ·obtain h24|h24:=lt_or_ge x1 3
        ·linarith only[f11_1,f17,h24]
        ·linarith only[bad,f10,f11,f13,f16,f19_1,f23,f5,f6,f9,h22,h24]
       ·linarith only[bad,f10,f13,f17,f20_1,f23,f36,f37,f5,f6,f7,f9,h23]
     ·linarith only[bad,f10,f13,f15,f19_1,f23,f27,f29,f5,f6,f9,h22,h23]
    ·obtain h25|h25:=lt_or_ge x6 1
     ·linarith only[f114_1,h22,h25]
     ·obtain h26|h26:=lt_or_ge x8 2
      ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f4_1,f6_1,f9,g1_1,h25,h26]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h26]
       ·obtain h27|h27:=lt_or_ge x4 1
        ·obtain f17|f17|f17:=f17
         ·linarith only[bad,f10,f114,f16,f17,f19,f23,f36,f37,f6_1,f9,g1,h25,h26,h27]
         ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f23,f9,g1,h26]
         ·linarith only[bad,f10,f114,f13,f17,f19_1,f23,f36,f37,f6_1,f9,g1,h25,h26,h27]
        ·obtain h28|h28:=lt_or_ge x2 0
         ·obtain h29|h29:=lt_or_ge x6 2
          ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f27,f29,f6,f9,g1,h26,h27,h29]
          ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h29]
         ·linarith only[bad,f10,f12,f13,f15,f16,f19_1,f27,f29,f6_1,f9,g1,h26,h27,h28]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h26]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4,f9,g1,h26]
 ·obtain f36|f36|f36|f36|f36|f36|f36|f36:=f36
  ·linarith only[bad,f10,f13,f14,f15,f19_1,f23,f36,f5,f9]
  ·linarith only[f13,f19,f36,f6,f7]
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f5,f7,f9]
   ·linarith only[f14,f20,f36,f7]
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·linarith only[bad,f10,f13,f14,f15,f20,f20_1,f23,f5,f9]
   ·linarith only[f14,f20,f20_1,f36,f7]
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f5,f6,f7,f9]
  ·linarith only[bad,f10,f13,f15,f19,f23,f36,f5,f6,f7,f9]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[bad,f10,f13,f14,f15,f19_1,f23,f37,f5,f9]
   ·linarith only[f13,f19,f37,f6,f7]
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f36,f5,f6_1,f9]
    ·linarith only[f14,f20,f37,f7]
   ·linarith only[bad,f10,f112,f14,f15,f36,f37,f5,f6_1,f7,f9]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f6,f7,f9]
   ·linarith only[f112,f13,f14,f36,f37,f6,f7]
   ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
    ·obtain h30|h30:=lt_or_ge x1 1
     ·linarith only[bad,f10,f110_1,f13,f14,f15,f19_1,f23,f5,f9,h30]
     ·linarith only[f11,f97,h30]
    ·obtain h31|h31:=lt_or_ge x1 2
     ·linarith only[f11_1,f97,h31]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f11,f17,h31]
      ·linarith only[bad,f10,f13,f16,f17,f19_1,f23,f27,f37,f4_1,f6_1,f9]
      ·linarith only[bad,f10,f11,f13,f17,f19_1,f23,f27,f37,f4_1,f6_1,f9,h31]
    ·obtain h32|h32:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h32]
     ·obtain h33|h33:=lt_or_ge x5 0
      ·linarith only[f113_1,f36,f97,h33]
      ·obtain h34|h34:=lt_or_ge x6 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f27,f37,f5,f6_1,f9]
        ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f20,f36,f5,f6,f9,h34]
       ·linarith only[f114,f97,h34]
    ·obtain h35|h35:=lt_or_ge x4 1
     ·linarith only[bad,f10,f13,f16,f19_1,f23,f27_1,f29_1,f4_1,f6_1,f9,f97,h35]
     ·obtain h36|h36:=lt_or_ge x6 2
      ·linarith only[f114_1,f97,h36]
      ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h36]
    ·obtain h37|h37:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h37]
     ·obtain h38|h38:=lt_or_ge x5 0
      ·obtain h39|h39:=lt_or_ge x8 1
       ·linarith only[bad,f10,f113_1,f14,f15,f19_1,f36,f4_1,f6_1,f9,g1_1,h38,h39]
       ·linarith only[bad,f10,f113_1,f16,f19_1,f23,f36,f6_1,f9,f97,g1,h38,h39]
      ·obtain h40|h40:=lt_or_ge x6 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f36,f5,f6_1,f9]
        ·linarith only[bad,f10,f111,f114_1,f13,f15,f19_1,f20,f36,f5,f9,h40]
       ·linarith only[bad,f10,f113,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,h38,h40]
    ·obtain h41|h41:=lt_or_ge x8 2
     ·linarith only[f19_1,f97,g9_1,h41]
     ·obtain h42|h42:=lt_or_ge ρ 0
      ·obtain h43|h43:=lt_or_ge x2 0
       ·obtain h44|h44:=lt_or_ge x6 2
        ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f19,f23,f4_1,f6,f9,h43,h44]
        ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h44]
       ·linarith only[f12,h42,h43]
      ·obtain f17|f17|f17:=f17
       ·obtain h45|h45:=lt_or_ge x1 2
        ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f9,f97,g1,h41,h42,h45]
        ·linarith only[f11,f17,h45]
       ·linarith only[bad,f10,f13,f16,f17,f19_1,f23,f27,f37,f4_1,f6_1,f9]
       ·linarith only[bad,f10,f13,f17,f19_1,f36,f6_1,f9,f97,g1,h41,h42]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f36,f4_1,f6_1,f9,f97]
    ·obtain h46|h46:=lt_or_ge x2 0
     ·obtain h47|h47:=lt_or_ge x6 2
      ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f19,f23,f4_1,f6,f9,h46,h47]
      ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h47]
     ·linarith only[f12,f97,h46]
    ·linarith only[f19,f97]
    ·linarith only[f19_1,f97]
   ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
    ·obtain h48|h48:=lt_or_ge x1 1
     ·linarith only[bad,f10,f110_1,f13,f14,f15,f19_1,f23,f5,f9,h48]
     ·linarith only[f11,f97,h48]
    ·obtain h49|h49:=lt_or_ge x1 2
     ·linarith only[f11_1,f97,h49]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f11,f17,h49]
      ·linarith only[bad,f10,f13,f16,f17,f19_1,f23,f36,f4_1,f6_1,f9]
      ·linarith only[bad,f10,f11,f13,f17,f19_1,f23,f36,f4_1,f6_1,f9,h49]
    ·obtain h50|h50:=lt_or_ge x3 0
     ·linarith only[f27_1,f36,h50]
     ·obtain h51|h51:=lt_or_ge x5 0
      ·linarith only[f113_1,f36,f97,h51]
      ·obtain h52|h52:=lt_or_ge x6 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f36,f5,f6_1,f9]
        ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f20,f27,f5,f6,f9,h50,h52]
       ·linarith only[f114,f97,h52]
    ·obtain h53|h53:=lt_or_ge x6 2
     ·linarith only[f114_1,f97,h53]
     ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h53]
    ·obtain h54|h54:=lt_or_ge x3 0
     ·linarith only[f27_1,f36,h54]
     ·obtain h55|h55:=lt_or_ge x5 0
      ·obtain h56|h56:=lt_or_ge x8 1
       ·linarith only[bad,f10,f113_1,f14,f15,f19_1,f36,f4_1,f6_1,f9,g1_1,h55,h56]
       ·linarith only[bad,f10,f113_1,f16,f19_1,f23,f27,f6_1,f9,f97,g1,h54,h55,h56]
      ·obtain h57|h57:=lt_or_ge x6 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f27,f5,f6_1,f9,h54]
        ·linarith only[bad,f10,f111,f114_1,f13,f15,f19_1,f20,f27,f5,f9,h54,h57]
       ·linarith only[bad,f10,f113,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,h55,h57]
    ·obtain h58|h58:=lt_or_ge x8 2
     ·linarith only[f19_1,f97,g9_1,h58]
     ·obtain h59|h59:=lt_or_ge ρ 0
      ·obtain h60|h60:=lt_or_ge x2 0
       ·obtain h61|h61:=lt_or_ge x6 2
        ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f19,f23,f4_1,f6,f9,h60,h61]
        ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h61]
       ·linarith only[f12,h59,h60]
      ·obtain f17|f17|f17:=f17
       ·obtain h62|h62:=lt_or_ge x1 2
        ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f9,f97,g1,h58,h59,h62]
        ·linarith only[f11,f17,h62]
       ·linarith only[bad,f10,f13,f16,f17,f19_1,f23,f36,f4_1,f6_1,f9]
       ·linarith only[bad,f10,f13,f17,f19_1,f36,f6_1,f9,f97,g1,h58,h59]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f36,f4_1,f6_1,f9,f97]
    ·obtain h63|h63:=lt_or_ge x2 0
     ·obtain h64|h64:=lt_or_ge x6 2
      ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f19,f23,f4_1,f6,f9,h63,h64]
      ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h64]
     ·linarith only[f12,f97,h63]
    ·linarith only[f19,f97]
    ·linarith only[f19_1,f97]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[bad,f10,f13,f14,f15,f19_1,f23,f37,f5,f9]
   ·linarith only[f13,f19,f37,f6,f7]
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f5,f7,f9]
    ·linarith only[f14,f20,f37,f7]
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[bad,f10,f13,f14,f15,f20,f20_1,f23,f5,f9]
    ·linarith only[f14,f20,f20_1,f37,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f6,f7,f9]
   ·linarith only[bad,f10,f13,f15,f19,f23,f37,f5,f6,f7,f9]
   ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
    ·obtain h65|h65:=lt_or_ge x1 1
     ·linarith only[bad,f10,f110_1,f13,f14,f15,f19_1,f23,f5,f9,h65]
     ·linarith only[f11,f97,h65]
    ·obtain h66|h66:=lt_or_ge x1 2
     ·linarith only[f11_1,f97,h66]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f11,f17,h66]
      ·linarith only[bad,f10,f13,f16,f17,f19_1,f23,f27,f37,f4_1,f6_1,f9]
      ·linarith only[bad,f10,f11,f13,f17,f19_1,f23,f27,f37,f4_1,f6_1,f9,h66]
    ·obtain h67|h67:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h67]
     ·obtain h68|h68:=lt_or_ge x5 0
      ·linarith only[f113_1,f27,f37,f97,h68]
      ·obtain h69|h69:=lt_or_ge x3 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f27,f37,f5,f6_1,f9]
        ·linarith only[bad,f10,f113,f13,f15,f19_1,f20,f36,f5,f6,f9,h68,h69]
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f27,f4_1,f6_1,f9,h69]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f27,f4_1,f6,f9,f97,h69]
    ·obtain h70|h70:=lt_or_ge x3 3
     ·obtain h71|h71:=lt_or_ge x4 1
      ·linarith only[bad,f10,f13,f16,f19_1,f23,f29_1,f36,f4_1,f6_1,f9,f97,h71]
      ·obtain h72|h72:=lt_or_ge x5 1
       ·linarith only[bad,f10,f113_1,f13,f16,f19_1,f23,f27,f29,f4_1,f6_1,f9,h71,h72]
       ·linarith only[f113,f36,f97,h70,h72]
     ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f27,f4_1,f6_1,f9,h70]
    ·obtain h73|h73:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h73]
     ·obtain h74|h74:=lt_or_ge x5 0
      ·obtain h75|h75:=lt_or_ge x8 1
       ·linarith only[bad,f10,f113_1,f14,f15,f19_1,f27,f37,f4_1,f6_1,f9,g1_1,h74,h75]
       ·linarith only[bad,f10,f113_1,f16,f19_1,f23,f27,f37,f6_1,f9,f97,g1,h74,h75]
      ·obtain h76|h76:=lt_or_ge x3 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f27,f37,f5,f6_1,f9]
        ·linarith only[bad,f10,f113,f13,f15,f19_1,f20,f36,f5,f6,f9,h74,h76]
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f27,f4_1,f6_1,f9,h76]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f27,f4_1,f6_1,f9,f97,h76]
    ·obtain h77|h77:=lt_or_ge x8 2
     ·linarith only[f19_1,f97,g9_1,h77]
     ·obtain h78|h78:=lt_or_ge ρ 0
      ·obtain h79|h79:=lt_or_ge x2 0
       ·obtain h80|h80:=lt_or_ge x6 2
        ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f19,f23,f4_1,f6,f9,h79,h80]
        ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h80]
       ·linarith only[f12,h78,h79]
      ·obtain f17|f17|f17:=f17
       ·obtain h81|h81:=lt_or_ge x1 2
        ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f9,f97,g1,h77,h78,h81]
        ·linarith only[f11,f17,h81]
       ·linarith only[bad,f10,f13,f16,f17,f19_1,f23,f27,f37,f4_1,f6_1,f9]
       ·linarith only[bad,f10,f13,f17,f19_1,f27,f37,f6_1,f9,f97,g1,h77,h78]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f27,f37,f4_1,f6_1,f9,f97]
    ·obtain h82|h82:=lt_or_ge x2 0
     ·obtain h83|h83:=lt_or_ge x6 2
      ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f19,f23,f4_1,f6,f9,h82,h83]
      ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h83]
     ·linarith only[f12,f97,h82]
    ·linarith only[f19,f97]
    ·linarith only[f19_1,f97]
   ·obtain h84|h84:=lt_or_ge x3 (-1)
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f14,f19,f20,f36,f6,f7,h84]
     ·obtain h85|h85:=lt_or_ge ρ 1
      ·linarith only[f14,f20_1,f23,f36,f6,h84,h85]
      ·obtain f17|f17|f17:=f17
       ·obtain h86|h86:=lt_or_ge x1 2
        ·linarith only[f11_1,f13,f20_1,f36,f6,f7,h84,h85,h86]
        ·linarith only[f11,f17,h86]
       ·obtain h87|h87:=lt_or_ge x1 3
        ·linarith only[f11_1,f17,h87]
        ·obtain h88|h88:=lt_or_ge x3 (-4)
         ·obtain h89|h89:=lt_or_ge x4 (-2)
          ·obtain f108|f108|f108:=f108
           ·linarith only[f108,f13,f14,f20_1,f36,f37,f6,f7,h89]
           ·linarith only[bad,f10,f108,f13,f16,f19_1,f23,f4,f5,f9]
           ·linarith only[bad,f10,f108,f13,f14,f20_1,f36,f37,f5,f6,f7,f9,h89]
          ·linarith only[f29,h88,h89]
         ·obtain h90|h90:=lt_or_ge t 1
          ·linarith only[bad,f10,f11,f13,f16,f19_1,f27,f5,f6,f9,h87,h88,h90]
          ·obtain h91|h91:=lt_or_ge x6 1
           ·linarith only[f114_1,h90,h91]
           ·linarith only[bad,f10,f114,f13,f16,f19_1,f23,f36,f4_1,f6_1,f9,h84,h91]
       ·linarith only[bad,f10,f13,f14,f17,f19_1,f5,f7,f9,h85]
    ·obtain h92|h92:=lt_or_ge x4 0
     ·linarith only[f37,h84,h92]
     ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
      ·obtain h93|h93:=lt_or_ge x1 1
       ·linarith only[bad,f10,f110_1,f13,f14,f15,f19_1,f23,f5,f9,h93]
       ·linarith only[f11,f97,h93]
      ·obtain h94|h94:=lt_or_ge x1 2
       ·linarith only[f11_1,f97,h94]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f11,f17,h94]
        ·linarith only[bad,f10,f13,f16,f17,f19_1,f23,f27,f29,f4_1,f6_1,f9,h92]
        ·linarith only[bad,f10,f11,f13,f17,f19_1,f23,f27,f29,f4_1,f6_1,f9,h92,h94]
      ·obtain h95|h95:=lt_or_ge x5 0
       ·linarith only[f113_1,f97,g5,h92,h95]
       ·obtain h96|h96:=lt_or_ge x3 1
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f27,f29,f5,f6_1,f9,h92]
         ·linarith only[bad,f10,f113,f13,f15,f19_1,f20,f36,f5,f6,f9,h95,h96]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f27,f4_1,f6_1,f9,h96]
         ·linarith only[bad,f10,f13,f15,f19_1,f20,f27,f4_1,f6,f9,f97,h96]
      ·obtain h97|h97:=lt_or_ge x3 3
       ·obtain h98|h98:=lt_or_ge x5 1
        ·linarith only[bad,f10,f113_1,f13,f16,f19_1,f23,f4_1,f6_1,f9,f97,h98]
        ·linarith only[f113,f36,f97,h97,h98]
       ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f27,f4_1,f6_1,f9,h97]
      ·obtain h99|h99:=lt_or_ge x5 0
       ·obtain h100|h100:=lt_or_ge x8 1
        ·linarith only[bad,f10,f113_1,f14,f15,f19_1,f27,f29,f4_1,f6_1,f9,g1_1,h100,h92,h99]
        ·linarith only[bad,f10,f113_1,f16,f19_1,f23,f27,f29,f6_1,f9,f97,g1,h100,h92,h99]
       ·obtain h101|h101:=lt_or_ge x3 1
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f27,f29,f5,f6_1,f9,h92]
         ·linarith only[bad,f10,f113,f13,f15,f19_1,f20,f36,f5,f6,f9,h101,h99]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f27,f4_1,f6_1,f9,h101]
         ·linarith only[bad,f10,f13,f15,f19_1,f20,f27,f4_1,f6_1,f9,f97,h101]
      ·obtain h102|h102:=lt_or_ge x8 2
       ·linarith only[f19_1,f97,g9_1,h102]
       ·obtain h103|h103:=lt_or_ge x4 1
        ·obtain f17|f17|f17:=f17
         ·linarith only[f13,f17,f19,f23,f36,f37,f6,f97,h103]
         ·linarith only[bad,f10,f13,f16,f17,f19_1,f23,f27,f29,f4_1,f6_1,f9,h92]
         ·linarith only[bad,f10,f13,f17,f19_1,f23,f36,f37,f6,f9,f97,g1,h102,h103]
        ·obtain h104|h104:=lt_or_ge x2 0
         ·obtain h105|h105:=lt_or_ge x6 2
          ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f23,f27,f29,f6,f9,g1,h102,h103,h104,h105]
          ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h105]
         ·linarith only[bad,f10,f12,f13,f15,f16,f19_1,f27,f29,f6_1,f9,g1,h102,h103,h104]
      ·linarith only[bad,f10,f13,f15,f16,f19_1,f27,f29,f4_1,f6_1,f9,f97,h92]
      ·obtain h106|h106:=lt_or_ge x2 0
       ·obtain h107|h107:=lt_or_ge x6 2
        ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f19,f23,f4_1,f6,f9,h106,h107]
        ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h107]
       ·linarith only[f12,f97,h106]
      ·linarith only[f19,f97]
      ·linarith only[f19_1,f97]
theorem bpSdeep3k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  194756*((8*a+20*ρ-8*τ))+2441952*(H)-305243*(y)-2441934*(τ)+3220957*(ucQ76 2 τ)+5679*(i)+426875*(m)-314632*((a%2))+5093669:=by
 have hL:=bpLdeep3k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep0 s dv info lev)
 linarith only[hL]
theorem bpLdeep3k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bpHdeep1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0 ≤ 2441952*H+1558048*a+5679*i+426875*m-314632*x0+3220957*xC-305243*y+3895120*ρ-3999982*τ+2177929:=by
 obtain ⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,f21,f22,f26,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,_,⟨f35,f35_1⟩,_,_,_,f42,f43,f97,_,_,⟨f111,_⟩,_,_,⟨_,f114_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,⟨g3,_⟩,⟨g4,_⟩,_,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2441952*H-1558048*a-5679*i-426875*m+314632*x0-3220957*xC+305243*y-3895120*ρ+3999982*τ-2177930 := by clear * - bad0;omega
 obtain f26|⟨f26,f26_1⟩:=f26
 ·obtain f21|f21|f21|f21:=f21
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain h1|h1:=lt_or_ge x5 0
    ·linarith only[f13,f19,f21,f26,f33_1,f6,f7,h1]
    ·obtain h2|h2:=lt_or_ge x6 0
     ·linarith only[f35_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge ρ 0
      ·obtain h4|h4:=lt_or_ge a 2
       ·linarith only[f26,f8,h3,h4]
       ·obtain h5|h5:=lt_or_ge x1 1
        ·linarith only[g2_1,h4,h5]
        ·obtain h6|h6:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,h4,h6]
         ·obtain f22|f22:=f22
          ·linarith only[f21,f22]
          ·obtain h7|h7:=lt_or_ge x6 1
           ·linarith only[bad,f10,f15,f19,f21,f26,f32,f33_1,f35_1,f3_1,f6_1,f9,h5,h6,h7]
           ·obtain h8|h8:=lt_or_ge x3 2
            ·linarith only[bad,f10,f15,f19,f21,f26,f31_1,f33,f35,f4_1,f6_1,f9,h7,h8]
            ·obtain h9|h9:=lt_or_ge x4 2
             ·linarith only[bad,f10,f111,f114_1,f13,f15,f20_1,f3_1,f8,f9,g2_1,g4,h8,h9]
             ·obtain h10|h10:=lt_or_ge x6 2
              ·linarith only[f31,f32,g7_1,h10,h8,h9]
              ·obtain h11|h11:=lt_or_ge x3 3
               ·linarith only[bad,f10,f15,f19,f21,f22,f31_1,f4_1,f6_1,f9,g7,h10,h11]
               ·obtain h12|h12:=lt_or_ge x1 5
                ·linarith only[bad,f10,f13,f15,f20_1,f3,f31,f4_1,f8,f9,h11,h12]
                ·obtain h13|h13:=lt_or_ge x4 3
                 ·linarith only[f13,f19,f32_1,f6,g2,h12,h13]
                 ·obtain h14|h14:=lt_or_ge x5 7
                  ·linarith only[bad,f10,f15,f19,f21,f22,f32,f33_1,f4_1,f6_1,f9,h13,h14]
                  ·obtain h15|h15:=lt_or_ge ρ (-5)
                   ·linarith only[bad,f10,f13,f15,f20_1,f21,f22,f4_1,f9,h15]
                   ·linarith only[bad,f10,f13,f15,f20_1,f21,f32,f4_1,f6_1,f9,h13,h15]
      ·linarith only[bad,f10,f13,f15,f20_1,f21,f5,f6_1,f9,g7,h2,h3]
   ·linarith only[f20,f21]
  ·obtain f42|f42|f42|f42|f42|f42|f42|f42:=f42
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain h16|h16:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f13,f15,f20_1,f21,f42,f4_1,f9,h16]
     ·obtain h17|h17:=lt_or_ge t 0
      ·linarith only[f13,f19,f6,f7,h17]
      ·linarith only[bad,f10,f13,f15,f20_1,f42,f5,f6_1,f9,h16,h17]
    ·linarith only[f20,f42]
   ·linarith only[f13,f19,f42,f6,f7]
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain h18|h18:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f15,f20_1,f21,f42,f4_1,f8,f9,h18]
     ·obtain h19|h19:=lt_or_ge t 0
      ·linarith only[f13,f19,f6,f7,h19]
      ·linarith only[bad,f10,f13,f15,f20,f20_1,f5,f6_1,f9,h18,h19]
    ·linarith only[f20,f26,f42,f7]
   ·linarith only[f19,f26,f42,f7,f8]
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[f13,f20_1,f42,f6,f7,f8]
    ·linarith only[f13,f19_1,f20,f42,f6,f7]
   ·linarith only[f13,f19,f26,f42,f6,f7,f8]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h20|h20:=lt_or_ge x5 0
      ·linarith only[f33_1,f42,h20]
      ·obtain h21|h21:=lt_or_ge x6 0
       ·linarith only[f35_1,h20,h21]
       ·obtain h22|h22:=lt_or_ge ρ 0
        ·linarith only[bad,f10,f13,f15,f20_1,f21,f43,f4_1,f9,h22]
        ·linarith only[bad,f10,f13,f15,f20_1,f43,f5,f6_1,f9,g7,h21,h22]
     ·linarith only[f20,f43]
    ·linarith only[f13,f19,f43,f6,f7]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h23|h23:=lt_or_ge x5 0
      ·linarith only[f33_1,f42,h23]
      ·obtain h24|h24:=lt_or_ge x6 0
       ·linarith only[f35_1,h23,h24]
       ·obtain h25|h25:=lt_or_ge ρ 0
        ·linarith only[bad,f10,f15,f20_1,f21,f43,f4_1,f8,f9,h25]
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f5,f6_1,f9,h23,h25]
     ·linarith only[f20,f26,f43,f7]
    ·linarith only[f19,f26,f43,f7,f8]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f20_1,f43,f6,f7,f8]
     ·linarith only[f13,f19_1,f20,f43,f6,f7]
    ·linarith only[f13,f26,f42,f43,f6,f7,f8]
    ·obtain h26|h26:=lt_or_ge x1 1
     ·obtain h27|h27:=lt_or_ge x6 0
      ·linarith only[f35_1,f43,h27]
      ·obtain h28|h28:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h29|h29:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h28,h29]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f43,f5,f6_1,f9,h29]
        ·obtain h30|h30:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,h30]
         ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f43,f5,f6,f9,h28,h30]
       ·obtain h31|h31:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f3,f31_1,f33,f43,f4_1,f6_1,f9,h26,h31]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f4_1,f6_1,f9,g2_1,h26,h28]
         ·obtain h32|h32:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,h32]
          ·linarith only[bad,f10,f11,f16,f19_1,f31,f4_1,f6_1,f9,g2_1,h26,h28,h31,h32]
     ·obtain h33|h33:=lt_or_ge x3 0
      ·obtain f17|f17|f17:=f17
       ·obtain h34|h34:=lt_or_ge x2 2
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,f26,f31_1,g2,h26,h33]
         ·linarith only[f11_1,f20_1,f26,f31_1,g2,h26,h33,h34]
        ·linarith only[f11,f17,h34]
       ·obtain h35|h35:=lt_or_ge x2 3
        ·linarith only[f11_1,f17,h35]
        ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f42,f4_1,f6_1,f9,h35]
       ·linarith only[bad,f10,f13,f17,f19_1,f21,f31_1,f42,f4_1,f6_1,f9,h33]
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·obtain h36|h36:=lt_or_ge x2 1
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·obtain h37|h37:=lt_or_ge t 1
          ·linarith only[f13,f19,f6,g2,h26,h37]
          ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f6_1,f9,h26,h37]
         ·linarith only[f11_1,f20,h36]
        ·linarith only[f11,f97,h36]
       ·obtain h38|h38:=lt_or_ge x2 2
        ·linarith only[f11_1,f97,h38]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f11,f17,h38]
         ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f31,f4_1,f9,h33]
         ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f31,f4_1,f9,h33,h38]
       ·obtain h39|h39:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h26,h39]
        ·linarith only[f32,f97,h39]
       ·obtain h40|h40:=lt_or_ge x1 3
        ·obtain h41|h41:=lt_or_ge x4 2
         ·linarith only[f32_1,f97,h41]
         ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h40,h41]
        ·obtain h42|h42:=lt_or_ge x4 2
         ·linarith only[f32_1,f97,h42]
         ·obtain h43|h43:=lt_or_ge x1 4
          ·obtain h44|h44:=lt_or_ge x3 2
           ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f32,f3_1,f6_1,f9,g2_1,h42,h43,h44]
           ·linarith only[bad,f10,f15,f19_1,f21,f31,f32,f3_1,f6_1,f9,g2_1,h42,h43,h44]
          ·obtain h45|h45:=lt_or_ge x5 4
           ·obtain h46|h46:=lt_or_ge x3 2
            ·linarith only[bad,f10,f13,f16,f21,f31_1,f32,f3_1,f6_1,f9,g2,h42,h43,h46]
            ·linarith only[f31,f32,f33_1,h42,h45,h46]
           ·obtain h47|h47:=lt_or_ge x6 2
            ·linarith only[f35_1,h45,h47]
            ·obtain h48|h48:=lt_or_ge ρ (-1)
             ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,h48]
             ·linarith only[bad,f10,f13,f16,f19_1,f32,f33,f3_1,f6_1,f9,h42,h43,h45,h48]
       ·obtain h49|h49:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h26,h49]
        ·linarith only[bad,f10,f15,f19_1,f26,f31,f32,f3_1,f6_1,f9,f97,h26,h33,h49]
       ·obtain h50|h50:=lt_or_ge x1 2
        ·linarith only[f19_1,f97,g2_1,h50]
        ·obtain h51|h51:=lt_or_ge ρ 0
         ·obtain h52|h52:=lt_or_ge x3 2
          ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[f19,f20,f26,f31_1,f97,h52]
           ·obtain h53|h53:=lt_or_ge x1 3
            ·obtain h54|h54:=lt_or_ge x4 2
             ·linarith only[f20,f20_1,f21,f32_1,f6,h51,h54]
             ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f3_1,f6_1,f9,g2_1,h53,h54]
            ·obtain h55|h55:=lt_or_ge t 4
             ·linarith only[f20_1,f21,f31_1,f6,g2,h51,h52,h53,h55]
             ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f4_1,f6_1,f9,h51,h52,h55]
          ·obtain h56|h56:=lt_or_ge x5 4
           ·linarith only[bad,f10,f13,f15,f19_1,f21,f31,f33_1,f4_1,f6,f9,h52,h56]
           ·obtain h57|h57:=lt_or_ge x6 2
            ·linarith only[f35_1,h56,h57]
            ·obtain h58|h58:=lt_or_ge x1 4
             ·linarith only[bad,f10,f13,f15,f19_1,f21,f33,f4_1,f6_1,f9,g2_1,h56,h58]
             ·obtain h59|h59:=lt_or_ge x0 1
              ·obtain h60|h60:=lt_or_ge a 9
               ·obtain h61|h61:=lt_or_ge ρ (-1)
                ·linarith only[bad,f10,f13,f15,f19_1,f21,f9,h59,h60,h61]
                ·linarith only[bad,f10,f13,f15,f19_1,f31,f9,h52,h59,h60,h61]
               ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f9,h59,h60]
              ·obtain h62|h62:=lt_or_ge t 5
               ·linarith only[bad,f10,f111,f13,f15,f21,f33,f9,g1,h56,h58,h59,h62]
               ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h62]
         ·obtain h63|h63:=lt_or_ge x5 1
          ·linarith only[f13,f31,f33_1,f6,f97,h33,h63]
          ·obtain h64|h64:=lt_or_ge xC 1
           ·obtain h65|h65:=lt_or_ge x3 1
            ·linarith only[f16,f31_1,f97,h51,h64,h65]
            ·obtain h66|h66:=lt_or_ge t 3
             ·obtain h67|h67:=lt_or_ge x5 2
              ·linarith only[f13,f31,f33_1,f6,f97,h65,h67]
              ·obtain h68|h68:=lt_or_ge x6 1
               ·linarith only[f35_1,h67,h68]
               ·obtain h69|h69:=lt_or_ge τ 2
                ·linarith only[bad,f10,f13,f15,f19_1,f3_1,f9,f97,h50,h51,h69]
                ·linarith only[bad,f10,f13,f15,f19_1,f31,f3_1,f6,f9,h50,h65,h66,h69]
             ·linarith only[bad,f10,f13,f16,f19_1,f4_1,f6_1,f9,h51,h64,h66]
           ·obtain h70|h70:=lt_or_ge x2 2
            ·linarith only[bad,f10,f11_1,f13,f19_1,f3_1,f9,f97,h50,h51,h64,h70]
            ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f4_1,f9,h33,h51,h70]
       ·obtain h71|h71:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h26,h71]
        ·linarith only[bad,f10,f13,f16,f19_1,f31,f32,f4_1,f6_1,f9,f97,h33,h71]
       ·obtain h72|h72:=lt_or_ge x3 2
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f4_1,f9,f97]
         ·obtain h73|h73:=lt_or_ge x1 3
          ·obtain h74|h74:=lt_or_ge x4 2
           ·linarith only[f20,f20_1,f21,f32_1,f6,f97,h74]
           ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h73,h74]
          ·obtain h75|h75:=lt_or_ge t 4
           ·linarith only[f20_1,f21,f31_1,f6,f97,g2,h72,h73,h75]
           ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f4_1,f6_1,f9,f97,h72,h75]
        ·obtain h76|h76:=lt_or_ge x5 4
         ·linarith only[bad,f10,f13,f15,f19_1,f21,f31,f33_1,f4_1,f6,f9,h72,h76]
         ·obtain h77|h77:=lt_or_ge x6 2
          ·linarith only[f35_1,h76,h77]
          ·obtain h78|h78:=lt_or_ge x1 4
           ·linarith only[bad,f10,f13,f15,f19_1,f21,f3,f33,f4_1,f6_1,f9,h76,h78]
           ·obtain h79|h79:=lt_or_ge x0 1
            ·obtain h80|h80:=lt_or_ge a 9
             ·obtain h81|h81:=lt_or_ge ρ (-1)
              ·linarith only[bad,f10,f13,f15,f19_1,f21,f9,h79,h80,h81]
              ·linarith only[bad,f10,f13,f15,f19_1,f31,f9,h72,h79,h80,h81]
             ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f9,h79,h80]
            ·obtain h82|h82:=lt_or_ge t 5
             ·linarith only[bad,f10,f111,f13,f15,f21,f33,f9,g1,h76,h78,h79,h82]
             ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h82]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
    ·obtain h83|h83:=lt_or_ge x1 1
     ·obtain h84|h84:=lt_or_ge x5 0
      ·linarith only[f33_1,f42,h84]
      ·obtain h85|h85:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h86|h86:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h85,h86]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f5,f6_1,f9,h84,h86]
        ·obtain h87|h87:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,h87]
         ·linarith only[bad,f10,f11,f13,f16,f19_1,f42,f5,f6,f9,h85,h87]
       ·obtain h88|h88:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f31_1,f42,f4_1,f6_1,f9,g2_1,h83,h88]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f4_1,f6_1,f9,g2_1,h83,h85]
         ·obtain h89|h89:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,h89]
          ·linarith only[bad,f10,f11,f16,f19_1,f3,f31,f4_1,f6_1,f9,h83,h85,h88,h89]
     ·obtain h90|h90:=lt_or_ge x3 0
      ·obtain f17|f17|f17:=f17
       ·obtain h91|h91:=lt_or_ge x2 2
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,f26,f31_1,g2,h83,h90]
         ·linarith only[f11_1,f20_1,f26,f31_1,g2,h83,h90,h91]
        ·linarith only[f11,f17,h91]
       ·obtain h92|h92:=lt_or_ge x2 3
        ·linarith only[f11_1,f17,h92]
        ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f42,f4_1,f6_1,f9,h92]
       ·linarith only[bad,f10,f13,f17,f19_1,f21,f31_1,f42,f4_1,f6_1,f9,h90]
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·obtain h93|h93:=lt_or_ge x2 1
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·obtain h94|h94:=lt_or_ge t 1
          ·linarith only[f13,f19,f6,g2,h83,h94]
          ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f6_1,f9,h83,h94]
         ·linarith only[f11_1,f20,h93]
        ·linarith only[f11,f97,h93]
       ·obtain h95|h95:=lt_or_ge x2 2
        ·linarith only[f11_1,f97,h95]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f11,f17,h95]
         ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f31,f4_1,f9,h90]
         ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f31,f4_1,f9,h90,h95]
       ·obtain h96|h96:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h83,h96]
        ·linarith only[f32,f97,h96]
       ·obtain h97|h97:=lt_or_ge x1 3
        ·obtain h98|h98:=lt_or_ge x4 2
         ·linarith only[f32_1,f97,h98]
         ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h97,h98]
        ·obtain h99|h99:=lt_or_ge x4 2
         ·linarith only[f32_1,f97,h99]
         ·obtain h100|h100:=lt_or_ge x1 4
          ·obtain h101|h101:=lt_or_ge x6 2
           ·linarith only[bad,f10,f16,f19_1,f21,f32,f33_1,f3_1,f43,f6_1,f9,g2_1,h100,h101,h99]
           ·linarith only[bad,f10,f15,f19_1,f21,f32,f33,f35,f3_1,f6_1,f9,g2_1,h100,h101,h99]
          ·obtain h102|h102:=lt_or_ge x5 4
           ·obtain h103|h103:=lt_or_ge x3 2
            ·linarith only[bad,f10,f13,f16,f21,f31_1,f32,f3_1,f6_1,f9,g2,h100,h103,h99]
            ·linarith only[f31,f32,f33_1,h102,h103,h99]
           ·obtain h104|h104:=lt_or_ge ρ (-1)
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,h104]
            ·linarith only[bad,f10,f13,f16,f19_1,f32,f33,f3_1,f6_1,f9,h100,h102,h104,h99]
       ·obtain h105|h105:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h105,h83]
        ·linarith only[bad,f10,f15,f19_1,f26,f31,f32,f3_1,f6_1,f9,f97,h105,h83,h90]
       ·obtain h106|h106:=lt_or_ge x1 2
        ·linarith only[f19_1,f97,g2_1,h106]
        ·obtain h107|h107:=lt_or_ge x6 1
         ·linarith only[f13,f31,f33_1,f43,f6,f97,h107,h90]
         ·obtain h108|h108:=lt_or_ge t 3
          ·obtain h109|h109:=lt_or_ge x2 1
           ·linarith only[bad,f10,f13,f15,f19_1,f21,f3_1,f4,f9,gdv,h106,h109]
           ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f35,f3_1,f6,f9,h106,h107,h108,h109]
          ·obtain h110|h110:=lt_or_ge x1 3
           ·obtain h111|h111:=lt_or_ge x4 2
            ·linarith only[f32_1,h108,h111]
            ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f3_1,f6_1,f9,g2_1,h110,h111]
           ·obtain h112|h112:=lt_or_ge x4 2
            ·linarith only[f32_1,h108,h112]
            ·obtain h113|h113:=lt_or_ge x1 4
             ·obtain h114|h114:=lt_or_ge x6 2
              ·linarith only[bad,f10,f16,f19_1,f21,f32,f33_1,f3_1,f43,f6_1,f9,g2_1,h112,h113,h114]
              ·linarith only[bad,f10,f15,f19_1,f21,f32,f33,f35,f3_1,f6_1,f9,g2_1,h112,h113,h114]
             ·obtain h115|h115:=lt_or_ge x5 4
              ·obtain h116|h116:=lt_or_ge x3 2
               ·linarith only[bad,f10,f13,f16,f21,f31_1,f32,f3_1,f6_1,f9,g2,h112,h113,h116]
               ·linarith only[f31,f32,f33_1,h112,h115,h116]
              ·obtain h117|h117:=lt_or_ge ρ (-1)
               ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,h117]
               ·linarith only[bad,f10,f13,f16,f19_1,f32,f33,f3_1,f6_1,f9,h112,h113,h115,h117]
       ·obtain h118|h118:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h118,h83]
        ·linarith only[bad,f10,f13,f16,f19_1,f31,f32,f4_1,f6_1,f9,f97,h118,h90]
       ·obtain h119|h119:=lt_or_ge x3 2
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f9,f97,h83]
         ·obtain h120|h120:=lt_or_ge x1 3
          ·obtain h121|h121:=lt_or_ge x4 2
           ·linarith only[f20,f20_1,f21,f32_1,f6,f97,h121]
           ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h120,h121]
          ·obtain h122|h122:=lt_or_ge t 4
           ·linarith only[f20_1,f21,f31_1,f6,f97,g2,h119,h120,h122]
           ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f4_1,f6_1,f9,f97,h119,h122]
        ·obtain h123|h123:=lt_or_ge x5 4
         ·linarith only[bad,f10,f13,f15,f19_1,f21,f31,f33_1,f4_1,f6,f9,h119,h123]
         ·obtain h124|h124:=lt_or_ge x1 4
          ·linarith only[bad,f10,f13,f15,f19_1,f21,f3,f33,f4_1,f6_1,f9,h123,h124]
          ·obtain h125|h125:=lt_or_ge x0 1
           ·obtain h126|h126:=lt_or_ge a 9
            ·obtain h127|h127:=lt_or_ge ρ (-1)
             ·linarith only[bad,f10,f13,f15,f19_1,f21,f9,h125,h126,h127]
             ·linarith only[bad,f10,f13,f15,f19_1,f31,f9,h119,h125,h126,h127]
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f9,h125,h126]
           ·obtain h128|h128:=lt_or_ge t 5
            ·linarith only[bad,f10,f111,f13,f15,f21,f33,f9,g1,h123,h124,h125,h128]
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h128]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h129|h129:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f13,f15,f20_1,f21,f43,f4_1,f9,h129]
      ·obtain h130|h130:=lt_or_ge t 0
       ·linarith only[f13,f19,f6,f7,h130]
       ·linarith only[bad,f10,f13,f15,f20_1,f43,f5,f6_1,f9,h129,h130]
     ·linarith only[f20,f43]
    ·linarith only[f13,f19,f43,f6,f7]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h131|h131:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f15,f20_1,f21,f43,f4_1,f8,f9,h131]
      ·obtain h132|h132:=lt_or_ge t 0
       ·linarith only[f13,f19,f6,f7,h132]
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f5,f6_1,f9,h131,h132]
     ·linarith only[f20,f26,f43,f7]
    ·linarith only[f19,f26,f43,f7,f8]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f20_1,f43,f6,f7,f8]
     ·linarith only[f13,f19_1,f20,f43,f6,f7]
    ·linarith only[f13,f19,f26,f43,f6,f7,f8]
    ·obtain h133|h133:=lt_or_ge x1 1
     ·obtain h134|h134:=lt_or_ge x6 0
      ·linarith only[f35_1,f43,h134]
      ·obtain h135|h135:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h136|h136:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h135,h136]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f43,f5,f6_1,f9,h136]
        ·obtain h137|h137:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,h137]
         ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f43,f5,f6,f9,h135,h137]
       ·obtain h138|h138:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f31_1,f33,f43,f4_1,f6_1,f9,g2_1,h133,h138]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f3,f4_1,f6_1,f9,h133,h135]
         ·obtain h139|h139:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,h139]
          ·linarith only[bad,f10,f11,f16,f19_1,f31,f4_1,f6_1,f9,g2_1,h133,h135,h138,h139]
     ·obtain h140|h140:=lt_or_ge x3 0
      ·obtain f17|f17|f17:=f17
       ·obtain h141|h141:=lt_or_ge x2 2
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,f26,f31_1,g2,h133,h140]
         ·linarith only[f11_1,f20_1,f26,f31_1,g2,h133,h140,h141]
        ·linarith only[f11,f17,h141]
       ·obtain h142|h142:=lt_or_ge x2 3
        ·linarith only[f11_1,f17,h142]
        ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f33,f43,f4_1,f6_1,f9,h142]
       ·linarith only[bad,f10,f13,f17,f19_1,f21,f31_1,f33,f43,f4_1,f6_1,f9,h140]
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·obtain h143|h143:=lt_or_ge x2 1
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·obtain h144|h144:=lt_or_ge t 1
          ·linarith only[f13,f19,f6,g2,h133,h144]
          ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f6_1,f9,h133,h144]
         ·linarith only[f11_1,f20,h143]
        ·linarith only[f11,f97,h143]
       ·obtain h145|h145:=lt_or_ge x2 2
        ·linarith only[f11_1,f97,h145]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f11,f17,h145]
         ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f31,f4_1,f9,h140]
         ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f31,f4_1,f9,h140,h145]
       ·obtain h146|h146:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h133,h146]
        ·linarith only[f32,f97,h146]
       ·obtain h147|h147:=lt_or_ge x1 3
        ·obtain h148|h148:=lt_or_ge x4 2
         ·linarith only[f32_1,f97,h148]
         ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h147,h148]
        ·obtain h149|h149:=lt_or_ge x4 2
         ·linarith only[f32_1,f97,h149]
         ·obtain h150|h150:=lt_or_ge x1 4
          ·obtain h151|h151:=lt_or_ge x3 2
           ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f32,f3_1,f6_1,f9,g2_1,h149,h150,h151]
           ·linarith only[bad,f10,f15,f19_1,f21,f31,f32,f3_1,f6_1,f9,g2_1,h149,h150,h151]
          ·obtain h152|h152:=lt_or_ge x6 2
           ·linarith only[bad,f10,f13,f16,f21,f32,f35_1,f3_1,f4,f42,f6_1,f9,h149,h150,h152]
           ·obtain h153|h153:=lt_or_ge ρ (-1)
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,h153]
            ·linarith only[bad,f10,f13,f16,f19_1,f3_1,f4,f6_1,f9,g7,h150,h152,h153]
       ·obtain h154|h154:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h133,h154]
        ·linarith only[bad,f10,f15,f19_1,f26,f31,f32,f3_1,f6_1,f9,f97,h133,h140,h154]
       ·obtain h155|h155:=lt_or_ge x1 2
        ·linarith only[f19_1,f97,g2_1,h155]
        ·obtain h156|h156:=lt_or_ge ρ 0
         ·obtain h157|h157:=lt_or_ge x3 2
          ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[f19,f20,f26,f31_1,f97,h157]
           ·obtain h158|h158:=lt_or_ge x1 3
            ·obtain h159|h159:=lt_or_ge x4 2
             ·linarith only[f20,f20_1,f21,f32_1,f6,h156,h159]
             ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f3_1,f6_1,f9,g2_1,h158,h159]
            ·obtain h160|h160:=lt_or_ge t 4
             ·linarith only[f20_1,f21,f31_1,f6,g2,h156,h157,h158,h160]
             ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f4_1,f6_1,f9,h156,h157,h160]
          ·obtain h161|h161:=lt_or_ge x6 2
           ·linarith only[bad,f10,f13,f15,f19_1,f31,f35_1,f3_1,f42,f6,f9,g8,gC,h155,h157,h161]
           ·obtain h162|h162:=lt_or_ge x1 4
            ·linarith only[bad,f10,f13,f15,f19_1,f21,f4_1,f6_1,f9,g2_1,g7,h161,h162]
            ·obtain h163|h163:=lt_or_ge x0 1
             ·obtain h164|h164:=lt_or_ge a 9
              ·obtain h165|h165:=lt_or_ge ρ (-1)
               ·linarith only[bad,f10,f13,f15,f19_1,f21,f9,h163,h164,h165]
               ·linarith only[bad,f10,f13,f15,f19_1,f31,f9,h157,h163,h164,h165]
              ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f9,h163,h164]
             ·obtain h166|h166:=lt_or_ge t 5
              ·linarith only[bad,f10,f111,f13,f15,f21,f31,f9,g1,h157,h162,h163,h166]
              ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h166]
         ·obtain h167|h167:=lt_or_ge xC 1
          ·obtain h168|h168:=lt_or_ge x3 1
           ·linarith only[f16,f31_1,f97,h156,h167,h168]
           ·obtain h169|h169:=lt_or_ge t 3
            ·obtain h170|h170:=lt_or_ge x6 1
             ·linarith only[f13,f31,f35_1,f42,f6,f97,h168,h170]
             ·obtain h171|h171:=lt_or_ge τ 2
              ·linarith only[bad,f10,f13,f15,f19_1,f3_1,f9,f97,h155,h156,h171]
              ·linarith only[bad,f10,f13,f15,f19_1,f31,f3_1,f6,f9,h155,h168,h169,h171]
            ·linarith only[bad,f10,f13,f16,f19_1,f4_1,f6_1,f9,h156,h167,h169]
          ·obtain h172|h172:=lt_or_ge x2 2
           ·linarith only[bad,f10,f11_1,f13,f19_1,f3_1,f9,f97,h155,h156,h167,h172]
           ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f4_1,f9,h140,h156,h172]
       ·obtain h173|h173:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h133,h173]
        ·linarith only[bad,f10,f13,f16,f19_1,f31,f32,f4_1,f6_1,f9,f97,h140,h173]
       ·obtain h174|h174:=lt_or_ge x3 2
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f4_1,f9,f97]
         ·obtain h175|h175:=lt_or_ge x1 3
          ·obtain h176|h176:=lt_or_ge x4 2
           ·linarith only[f20,f20_1,f21,f32_1,f6,f97,h176]
           ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f4_1,f6_1,f9,g2_1,h175,h176]
          ·obtain h177|h177:=lt_or_ge t 4
           ·linarith only[f20_1,f21,f31_1,f6,f97,g2,h174,h175,h177]
           ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f4_1,f6_1,f9,f97,h174,h177]
        ·obtain h178|h178:=lt_or_ge x6 2
         ·linarith only[bad,f10,f13,f15,f19_1,f31,f35_1,f42,f4_1,f6,f9,g8,gC,h174,h178]
         ·obtain h179|h179:=lt_or_ge x1 4
          ·linarith only[bad,f10,f13,f15,f19_1,f21,f3,f33,f35,f4_1,f6_1,f9,h178,h179]
          ·obtain h180|h180:=lt_or_ge x0 1
           ·obtain h181|h181:=lt_or_ge a 9
            ·obtain h182|h182:=lt_or_ge ρ (-1)
             ·linarith only[bad,f10,f13,f15,f19_1,f21,f9,h180,h181,h182]
             ·linarith only[bad,f10,f13,f15,f19_1,f31,f9,h174,h180,h181,h182]
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f9,h180,h181]
           ·obtain h183|h183:=lt_or_ge t 5
            ·linarith only[bad,f10,f111,f13,f15,f21,f31,f9,g1,h174,h179,h180,h183]
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h183]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
    ·obtain h184|h184:=lt_or_ge x6 0
     ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·linarith only[f13,f19,f20,f26,f42,f43,f6,f7,h184]
      ·obtain h185|h185:=lt_or_ge x2 2
       ·linarith only[f11_1,f13,f20_1,f26,f42,f43,f6,f7,h184,h185]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f11,f17,h185]
        ·obtain h186|h186:=lt_or_ge x2 3
         ·linarith only[f11_1,f17,h186]
         ·obtain h187|h187:=lt_or_ge x3 (-4)
          ·obtain h188|h188:=lt_or_ge x6 (-2)
           ·obtain f18|f18|f18:=f18
            ·linarith only[f13,f18,f20_1,f26,f42,f43,f6,f7,h188]
            ·obtain h189|h189:=lt_or_ge x2 5
             ·linarith only[f11_1,f18,h189]
             ·obtain h190|h190:=lt_or_ge x5 (-7)
              ·obtain h191|h191:=lt_or_ge xC 9
               ·linarith only[f13,f16,f20_1,f26,f42,f6,f7,h190,h191]
               ·linarith only[bad,f10,f13,f16,f19_1,f21,f26,f5,f9,h191]
              ·obtain h192|h192:=lt_or_ge x6 (-3)
               ·linarith only[f43,h190,h192]
               ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f33,f35,f4_1,f6_1,f9,h189,h192]
            ·linarith only[bad,f10,f13,f18,f20_1,f26,f42,f43,f5,f6,f7,f9,h188]
           ·linarith only[bad,f10,f13,f16,f19_1,f21,f31_1,f33,f35,f4_1,f6_1,f9,h187,h188]
          ·obtain h193|h193:=lt_or_ge t 1
           ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f5,f6,f9,h186,h187,h193]
           ·obtain h194|h194:=lt_or_ge x1 1
            ·obtain h195|h195:=lt_or_ge x4 1
             ·linarith only[f32_1,h193,h195]
             ·linarith only[bad,f10,f11,f16,f19_1,f31,f32,f4_1,f6_1,f9,g2_1,h186,h187,h194,h195]
            ·obtain h196|h196:=lt_or_ge x4 1
             ·linarith only[f32_1,h193,h196]
             ·obtain h197|h197:=lt_or_ge x1 2
              ·obtain h198|h198:=lt_or_ge x3 (-3)
               ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f32,f3_1,f6_1,f9,g2_1,h196,h197,h198]
               ·linarith only[bad,f10,f11,f16,f19_1,f31,f32,f3_1,f6_1,f9,g2_1,h186,h196,h197,h198]
              ·obtain h199|h199:=lt_or_ge ρ 2
               ·linarith only[bad,f10,f16,f20_1,f21,f3_1,f4,f42,f43,f6,f9,h184,h197,h199]
               ·linarith only[bad,f10,f13,f16,f19_1,f31,f3_1,f4,f9,h187,h197,h199]
        ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f26,f5,f9,h185]
     ·obtain h200|h200:=lt_or_ge x1 1
      ·obtain h201|h201:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h202|h202:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h201,h202]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f35,f5,f6_1,f9,h184,h202]
        ·obtain h203|h203:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,h203]
         ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f35,f5,f6,f9,h184,h201,h203]
       ·obtain h204|h204:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f3,f31_1,f33,f35,f4_1,f6_1,f9,h184,h200,h204]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f4_1,f6_1,f9,g2_1,h200,h201]
         ·obtain h205|h205:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,h205]
          ·linarith only[bad,f10,f11,f16,f19_1,f31,f4_1,f6_1,f9,g2_1,h200,h201,h204,h205]
      ·obtain h206|h206:=lt_or_ge x3 0
       ·obtain f17|f17|f17:=f17
        ·obtain h207|h207:=lt_or_ge x2 2
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[f19,f20,f26,f31_1,g2,h200,h206]
          ·linarith only[f11_1,f20_1,f26,f31_1,g2,h200,h206,h207]
         ·linarith only[f11,f17,h207]
        ·obtain h208|h208:=lt_or_ge x2 3
         ·linarith only[f11_1,f17,h208]
         ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f33,f35,f4_1,f6_1,f9,h184,h208]
        ·linarith only[bad,f10,f13,f17,f19_1,f21,f31_1,f33,f35,f4_1,f6_1,f9,h184,h206]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·obtain h209|h209:=lt_or_ge x2 1
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·obtain h210|h210:=lt_or_ge t 1
           ·linarith only[f13,f19,f6,g2,h200,h210]
           ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f4_1,f6_1,f9,h210]
          ·linarith only[f11_1,f20,h209]
         ·linarith only[f11,f97,h209]
        ·obtain h211|h211:=lt_or_ge x2 2
         ·linarith only[f11_1,f97,h211]
         ·obtain f17|f17|f17:=f17
          ·linarith only[f11,f17,h211]
          ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f31,f4_1,f9,h206]
          ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f31,f4_1,f9,h206,h211]
        ·obtain h212|h212:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,g2,h200,h212]
         ·linarith only[f32,f97,h212]
        ·obtain h213|h213:=lt_or_ge x1 3
         ·obtain h214|h214:=lt_or_ge x4 2
          ·linarith only[f32_1,f97,h214]
          ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h213,h214]
         ·obtain h215|h215:=lt_or_ge x4 2
          ·linarith only[f32_1,f97,h215]
          ·obtain h216|h216:=lt_or_ge x1 4
           ·obtain h217|h217:=lt_or_ge x3 2
            ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f32,f3_1,f6_1,f9,g2_1,h215,h216,h217]
            ·linarith only[bad,f10,f15,f19_1,f21,f31,f32,f3_1,f6_1,f9,g2_1,h215,h216,h217]
           ·obtain h218|h218:=lt_or_ge ρ (-1)
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,h218]
            ·obtain h219|h219:=lt_or_ge x3 2
             ·linarith only[bad,f10,f13,f16,f21,f31_1,f32,f3_1,f6_1,f9,g2,h215,h216,h219]
             ·linarith only[bad,f10,f13,f15,f16,f19_1,f31,f3_1,f9,h216,h218,h219]
        ·obtain h220|h220:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,g2,h200,h220]
         ·linarith only[bad,f10,f15,f19_1,f26,f31,f32,f3_1,f6_1,f9,f97,h200,h206,h220]
        ·obtain h221|h221:=lt_or_ge x1 2
         ·linarith only[f19_1,f97,g2_1,h221]
         ·obtain h222|h222:=lt_or_ge ρ 0
          ·obtain h223|h223:=lt_or_ge x3 2
           ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
            ·linarith only[f19,f20,f26,f31_1,f97,h223]
            ·obtain h224|h224:=lt_or_ge x1 3
             ·obtain h225|h225:=lt_or_ge x4 2
              ·linarith only[f20,f20_1,f21,f32_1,f6,h222,h225]
              ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f3_1,f6_1,f9,g2_1,h224,h225]
             ·obtain h226|h226:=lt_or_ge t 4
              ·linarith only[f20_1,f21,f31_1,f6,g2,h222,h223,h224,h226]
              ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f4_1,f6_1,f9,h222,h223,h226]
           ·obtain h227|h227:=lt_or_ge x1 4
            ·obtain h228|h228:=lt_or_ge t 4
             ·linarith only[bad,f10,f13,f15,f19_1,f21,f31,f4_1,f6,f9,h223,h228]
             ·linarith only[bad,f10,f15,f19_1,f21,f3,f31,f4_1,f6_1,f9,h223,h227,h228]
            ·obtain h229|h229:=lt_or_ge x0 1
             ·obtain h230|h230:=lt_or_ge a 9
              ·obtain h231|h231:=lt_or_ge ρ (-1)
               ·linarith only[bad,f10,f13,f15,f19_1,f21,f9,h229,h230,h231]
               ·linarith only[bad,f10,f13,f15,f19_1,f31,f9,h223,h229,h230,h231]
              ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f9,h229,h230]
             ·obtain h232|h232:=lt_or_ge t 5
              ·linarith only[bad,f10,f111,f13,f15,f21,f31,f9,g1,h223,h227,h229,h232]
              ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h232]
          ·obtain h233|h233:=lt_or_ge x6 1
           ·linarith only[f13,f31,f42,f43,f6,f97,h206,h233]
           ·obtain h234|h234:=lt_or_ge x0 1
            ·obtain h235|h235:=lt_or_ge x1 3
             ·obtain h236|h236:=lt_or_ge τ 2
              ·linarith only[bad,f10,f13,f15,f19_1,f9,g2,h221,h222,h234,h236]
              ·linarith only[bad,f10,f13,f16,f19_1,f33,f35,f6_1,f9,g1_1,h233,h234,h235,h236]
             ·linarith only[bad,f10,f13,f16,f19_1,f33,f35,f3_1,f4,f6_1,f9,h222,h233,h235]
            ·obtain h237|h237:=lt_or_ge t 3
             ·linarith only[bad,f10,f111,f13,f15,f33,f35,f9,g1,h221,h222,h233,h234,h237]
             ·obtain h238|h238:=lt_or_ge x1 3
              ·linarith only[bad,f10,f16,f19_1,f33,f35,f4_1,f6_1,f9,g2_1,h222,h233,h237,h238]
              ·linarith only[bad,f10,f13,f16,f19_1,f33,f35,f3_1,f6_1,f9,h222,h233,h234,h238]
        ·obtain h239|h239:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,g2,h200,h239]
         ·linarith only[bad,f10,f13,f16,f19_1,f31,f32,f4_1,f6_1,f9,f97,h206,h239]
        ·obtain h240|h240:=lt_or_ge x3 2
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f9,f97,h200]
          ·obtain h241|h241:=lt_or_ge x1 3
           ·obtain h242|h242:=lt_or_ge x4 2
            ·linarith only[f20,f20_1,f21,f32_1,f6,f97,h242]
            ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f4_1,f6_1,f9,g2_1,h241,h242]
           ·obtain h243|h243:=lt_or_ge t 4
            ·linarith only[f20_1,f21,f31_1,f6,f97,g2,h240,h241,h243]
            ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f4_1,f6_1,f9,f97,h240,h243]
         ·obtain h244|h244:=lt_or_ge x1 4
          ·obtain h245|h245:=lt_or_ge t 4
           ·linarith only[bad,f10,f13,f15,f19_1,f21,f31,f4_1,f6,f9,h240,h245]
           ·linarith only[bad,f10,f15,f19_1,f21,f3,f31,f4_1,f6_1,f9,h240,h244,h245]
          ·obtain h246|h246:=lt_or_ge x0 1
           ·obtain h247|h247:=lt_or_ge a 9
            ·obtain h248|h248:=lt_or_ge ρ (-1)
             ·linarith only[bad,f10,f13,f15,f19_1,f21,f9,h246,h247,h248]
             ·linarith only[bad,f10,f13,f15,f19_1,f31,f9,h240,h246,h247,h248]
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f9,h246,h247]
           ·obtain h249|h249:=lt_or_ge t 5
            ·linarith only[bad,f10,f111,f13,f15,f21,f31,f9,g1,h240,h244,h246,h249]
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h249]
        ·linarith only[f19,f97]
        ·linarith only[f19_1,f97]
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain h250|h250:=lt_or_ge x5 0
    ·linarith only[f13,f19,f20,f26,f33_1,f6,f7,h250]
    ·obtain h251|h251:=lt_or_ge x6 0
     ·linarith only[f35_1,h250,h251]
     ·obtain h252|h252:=lt_or_ge x1 1
      ·obtain h253|h253:=lt_or_ge ρ 0
       ·linarith only[f26,f8,g2_1,h252,h253]
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f5,f6_1,f9,h250,h253]
      ·obtain h254|h254:=lt_or_ge x4 1
       ·linarith only[f13,f19,f32_1,f6,g2,h252,h254]
       ·obtain f22|f22:=f22
        ·linarith only[f20,f22]
        ·obtain h255|h255:=lt_or_ge x6 1
         ·linarith only[f19,f20,f21,f32,f6_1,g2,g7_1,h252,h254,h255]
         ·obtain h256|h256:=lt_or_ge x3 2
          ·linarith only[bad,f10,f15,f19,f20,f21,f31_1,f4_1,f6_1,f9,g7,h255,h256]
          ·obtain h257|h257:=lt_or_ge x4 2
           ·linarith only[bad,f10,f114_1,f13,f15,f20_1,f31,f4_1,f6,f8,f9,h256,h257]
           ·obtain h258|h258:=lt_or_ge x6 2
            ·linarith only[f31,f32,g7_1,h256,h257,h258]
            ·obtain h259|h259:=lt_or_ge x3 3
             ·linarith only[bad,f10,f15,f19,f20,f21,f31_1,f33,f35,f4_1,f6_1,f9,h258,h259]
             ·obtain h260|h260:=lt_or_ge x1 5
              ·linarith only[bad,f10,f13,f15,f20_1,f3,f31,f4_1,f8,f9,h259,h260]
              ·obtain h261|h261:=lt_or_ge x4 3
               ·linarith only[f13,f19,f32_1,f6,g2,h260,h261]
               ·obtain h262|h262:=lt_or_ge x5 7
                ·linarith only[bad,f10,f15,f19,f20,f21,f32,f33_1,f4_1,f6_1,f9,h261,h262]
                ·obtain h263|h263:=lt_or_ge ρ (-5)
                 ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f4_1,f9,h263]
                 ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f4_1,f6_1,f9,h262,h263]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·linarith only[f20,f43]
    ·linarith only[f13,f20_1,f43,f6,f7]
    ·linarith only[f13,f20,f21,f43,f7]
    ·linarith only[f13,f20,f20_1,f21,f43,f7]
    ·linarith only[f13,f19_1,f20,f43,f6,f7]
    ·linarith only[f13,f20,f20_1,f21,f43,f6,f7]
    ·obtain h264|h264:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h264]
     ·obtain h265|h265:=lt_or_ge x6 0
      ·linarith only[f35_1,f43,h265]
      ·obtain h266|h266:=lt_or_ge t 1
       ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f43,f5,f6,f9,h264,h266]
       ·obtain h267|h267:=lt_or_ge x1 1
        ·linarith only[bad,f10,f11,f16,f19_1,f21,f4_1,f6_1,f9,g2_1,h264,h266,h267]
        ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
         ·linarith only[f11,f97,h264]
         ·linarith only[bad,f10,f13,f16,f19_1,f21,f3_1,f4_1,f9,f97,h267]
         ·obtain h268|h268:=lt_or_ge x4 1
          ·linarith only[f32_1,h266,h268]
          ·linarith only[f32,f97,h268]
         ·obtain h269|h269:=lt_or_ge x1 3
          ·linarith only[bad,f10,f11,f16,f19_1,f21,f4_1,f6_1,f9,f97,g2_1,h264,h269]
          ·obtain h270|h270:=lt_or_ge t 4
           ·obtain h271|h271:=lt_or_ge x4 2
            ·linarith only[f32_1,f97,h271]
            ·linarith only[f32,h270,h271]
           ·obtain h272|h272:=lt_or_ge x1 4
            ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h264,h270,h272]
            ·obtain h273|h273:=lt_or_ge t 5
             ·obtain h274|h274:=lt_or_ge x5 4
              ·linarith only[bad,f10,f13,f16,f20_1,f21,f33_1,f3_1,f4,f9,h270,h272,h274]
              ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f33,f3_1,f9,h264,h272,h273,h274]
             ·obtain h275|h275:=lt_or_ge x1 5
              ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h264,h273,h275]
              ·obtain h276|h276:=lt_or_ge t 6
               ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f21,f3_1,f9,h264,h275,h276]
               ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h264,h276]
         ·obtain h277|h277:=lt_or_ge x4 1
          ·linarith only[f32_1,h266,h277]
          ·linarith only[bad,f10,f11,f16,f19_1,f21,f32,f3_1,f6_1,f9,f97,h264,h267,h277]
         ·obtain h278|h278:=lt_or_ge x1 2
          ·linarith only[f19_1,f97,g2_1,h278]
          ·obtain h279|h279:=lt_or_ge t 3
           ·obtain h280|h280:=lt_or_ge x3 1
            ·linarith only[bad,f10,f13,f16,f20_1,f21,f31_1,f9,f97,g1,h278,h280]
            ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f6,f9,g1,h264,h278,h279,h280]
           ·obtain h281|h281:=lt_or_ge x1 3
            ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h264,h279,h281]
            ·obtain h282|h282:=lt_or_ge t 4
             ·obtain h283|h283:=lt_or_ge x4 2
              ·linarith only[f32_1,h279,h283]
              ·linarith only[f32,h282,h283]
             ·obtain h284|h284:=lt_or_ge x1 4
              ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h264,h282,h284]
              ·obtain h285|h285:=lt_or_ge t 5
               ·obtain h286|h286:=lt_or_ge x5 4
                ·linarith only[bad,f10,f13,f16,f20_1,f21,f33_1,f3_1,f4,f9,h282,h284,h286]
                ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f33,f3_1,f9,h264,h284,h285,h286]
               ·obtain h287|h287:=lt_or_ge x1 5
                ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h264,h285,h287]
                ·obtain h288|h288:=lt_or_ge t 6
                 ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f21,f3_1,f9,h264,h287,h288]
                 ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h264,h288]
         ·obtain h289|h289:=lt_or_ge x4 1
          ·linarith only[f32_1,h266,h289]
          ·linarith only[bad,f10,f13,f16,f19_1,f21,f32,f4_1,f6_1,f9,f97,h289]
         ·obtain h290|h290:=lt_or_ge x1 4
          ·linarith only[f11,f13,f21,f97,g2_1,h264,h290]
          ·obtain h291|h291:=lt_or_ge t 5
           ·obtain h292|h292:=lt_or_ge x5 4
            ·linarith only[f13,f20_1,f21,f33_1,f6,f97,g2,h290,h292]
            ·linarith only[bad,f10,f111,f13,f15,f19_1,f33,f9,g1,g3,h264,h290,h291,h292]
           ·obtain h293|h293:=lt_or_ge x1 5
            ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h264,h291,h293]
            ·obtain h294|h294:=lt_or_ge t 6
             ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f21,f3_1,f9,h264,h293,h294]
             ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h264,h294]
         ·linarith only[f20_1,f97]
         ·linarith only[f19_1,f97]
    ·obtain h295|h295:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h295]
     ·obtain f42|f42|f42|f42|f42|f42|f42|f42:=f42
      ·linarith only[f20,f42]
      ·linarith only[f13,f20_1,f42,f6,f7]
      ·linarith only[f13,f20,f21,f42,f7]
      ·linarith only[f13,f20,f20_1,f21,f42,f7]
      ·linarith only[f13,f19_1,f20,f42,f6,f7]
      ·linarith only[f13,f20,f20_1,f21,f42,f6,f7]
      ·obtain h296|h296:=lt_or_ge x5 0
       ·linarith only[f33_1,f42,h296]
       ·obtain h297|h297:=lt_or_ge t 1
        ·linarith only[bad,f10,f11,f13,f16,f19_1,f42,f5,f6,f9,h295,h297]
        ·obtain h298|h298:=lt_or_ge x1 1
         ·linarith only[bad,f10,f11,f16,f19_1,f21,f3,f4_1,f6_1,f9,h295,h297,h298]
         ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
          ·linarith only[f11,f97,h295]
          ·linarith only[bad,f10,f13,f16,f19_1,f21,f3_1,f4_1,f9,f97,h298]
          ·obtain h299|h299:=lt_or_ge x4 1
           ·linarith only[f32_1,h297,h299]
           ·linarith only[f32,f97,h299]
          ·obtain h300|h300:=lt_or_ge x1 3
           ·linarith only[bad,f10,f11,f16,f19_1,f21,f4_1,f6_1,f9,f97,g2_1,h295,h300]
           ·obtain h301|h301:=lt_or_ge t 4
            ·obtain h302|h302:=lt_or_ge x4 2
             ·linarith only[f32_1,f97,h302]
             ·linarith only[f32,h301,h302]
            ·obtain h303|h303:=lt_or_ge x1 4
             ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h295,h301,h303]
             ·obtain h304|h304:=lt_or_ge t 5
              ·obtain h305|h305:=lt_or_ge x5 4
               ·linarith only[bad,f10,f13,f16,f20_1,f21,f33_1,f3_1,f4,f9,h301,h303,h305]
               ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f33,f3_1,f9,h295,h303,h304,h305]
              ·obtain h306|h306:=lt_or_ge x1 5
               ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h295,h304,h306]
               ·obtain h307|h307:=lt_or_ge t 6
                ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f21,f3_1,f9,h295,h306,h307]
                ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h295,h307]
          ·obtain h308|h308:=lt_or_ge x4 1
           ·linarith only[f32_1,h297,h308]
           ·linarith only[bad,f10,f11,f16,f19_1,f21,f32,f3_1,f6_1,f9,f97,h295,h298,h308]
          ·obtain h309|h309:=lt_or_ge x1 2
           ·linarith only[f19_1,f97,g2_1,h309]
           ·obtain h310|h310:=lt_or_ge t 3
            ·obtain h311|h311:=lt_or_ge x6 1
             ·linarith only[bad,f10,f13,f16,f20_1,f21,f33_1,f43,f6,f9,f97,g1,h309,h311]
             ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f35,f6,f9,g1,h295,h309,h310,h311]
            ·obtain h312|h312:=lt_or_ge x1 3
             ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h295,h310,h312]
             ·obtain h313|h313:=lt_or_ge t 4
              ·obtain h314|h314:=lt_or_ge x4 2
               ·linarith only[f32_1,h310,h314]
               ·linarith only[f32,h313,h314]
              ·obtain h315|h315:=lt_or_ge x1 4
               ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h295,h313,h315]
               ·obtain h316|h316:=lt_or_ge t 5
                ·obtain h317|h317:=lt_or_ge x5 4
                 ·linarith only[bad,f10,f13,f16,f20_1,f21,f33_1,f3_1,f4,f9,h313,h315,h317]
                 ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f33,f3_1,f9,h295,h315,h316,h317]
                ·obtain h318|h318:=lt_or_ge x1 5
                 ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h295,h316,h318]
                 ·obtain h319|h319:=lt_or_ge t 6
                  ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f21,f3_1,f9,h295,h318,h319]
                  ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h295,h319]
          ·obtain h320|h320:=lt_or_ge x4 1
           ·linarith only[f32_1,h297,h320]
           ·linarith only[bad,f10,f13,f16,f19_1,f21,f32,f4_1,f6_1,f9,f97,h320]
          ·obtain h321|h321:=lt_or_ge x6 2
           ·linarith only[f11,f13,f20_1,f21,f33_1,f43,f6,f97,h295,h321]
           ·obtain h322|h322:=lt_or_ge x1 4
            ·linarith only[f11,f19_1,f21,f6_1,f97,g2_1,g7,h295,h321,h322]
            ·obtain h323|h323:=lt_or_ge t 5
             ·linarith only[bad,f10,f111,f13,f15,f19_1,f9,g1,g3,g7,h295,h321,h322,h323]
             ·obtain h324|h324:=lt_or_ge x1 5
              ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h295,h323,h324]
              ·obtain h325|h325:=lt_or_ge t 6
               ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f21,f3_1,f9,h295,h324,h325]
               ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h295,h325]
          ·linarith only[f20_1,f97]
          ·linarith only[f19_1,f97]
      ·obtain h326|h326:=lt_or_ge t 1
       ·obtain h327|h327:=lt_or_ge x3 0
        ·linarith only[bad,f10,f13,f16,f20_1,f21,f31_1,f5,f7,f9,h327]
        ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f5,f6,f9,h295,h326,h327]
       ·obtain h328|h328:=lt_or_ge x1 1
        ·linarith only[bad,f10,f11,f16,f19_1,f21,f4_1,f6_1,f9,g2_1,h295,h326,h328]
        ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
         ·linarith only[f11,f97,h295]
         ·linarith only[bad,f10,f13,f16,f19_1,f21,f3_1,f4_1,f9,f97,h328]
         ·obtain h329|h329:=lt_or_ge x4 1
          ·linarith only[f32_1,h326,h329]
          ·linarith only[f32,f97,h329]
         ·obtain h330|h330:=lt_or_ge x1 3
          ·linarith only[bad,f10,f11,f16,f19_1,f21,f4_1,f6_1,f9,f97,g2_1,h295,h330]
          ·obtain h331|h331:=lt_or_ge t 4
           ·obtain h332|h332:=lt_or_ge x4 2
            ·linarith only[f32_1,f97,h332]
            ·linarith only[f32,h331,h332]
           ·obtain h333|h333:=lt_or_ge x1 4
            ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h295,h331,h333]
            ·obtain h334|h334:=lt_or_ge t 5
             ·obtain h335|h335:=lt_or_ge ρ (-1)
              ·linarith only[f11,f13,f20_1,f21,f6,h295,h334,h335]
              ·obtain h336|h336:=lt_or_ge x3 2
               ·linarith only[bad,f10,f13,f16,f20_1,f21,f31_1,f3_1,f4,f9,h333,h336]
               ·linarith only[bad,f10,f13,f16,f19_1,f31,f3_1,f4,f9,h333,h335,h336]
             ·obtain h337|h337:=lt_or_ge x1 5
              ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h295,h334,h337]
              ·obtain h338|h338:=lt_or_ge t 6
               ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f21,f3_1,f9,h295,h337,h338]
               ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h295,h338]
         ·obtain h339|h339:=lt_or_ge x4 1
          ·linarith only[f32_1,h326,h339]
          ·linarith only[bad,f10,f11,f16,f19_1,f21,f32,f3_1,f6_1,f9,f97,h295,h328,h339]
         ·obtain h340|h340:=lt_or_ge x1 2
          ·linarith only[f19_1,f97,g2_1,h340]
          ·obtain h341|h341:=lt_or_ge t 3
           ·obtain h342|h342:=lt_or_ge x3 1
            ·linarith only[bad,f10,f13,f16,f20_1,f21,f31_1,f9,f97,g1,h340,h342]
            ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f6,f9,g1,h295,h340,h341,h342]
           ·obtain h343|h343:=lt_or_ge x1 3
            ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h295,h341,h343]
            ·obtain h344|h344:=lt_or_ge t 4
             ·obtain h345|h345:=lt_or_ge x4 2
              ·linarith only[f32_1,h341,h345]
              ·linarith only[f32,h344,h345]
             ·obtain h346|h346:=lt_or_ge x1 4
              ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h295,h344,h346]
              ·obtain h347|h347:=lt_or_ge t 5
               ·obtain h348|h348:=lt_or_ge ρ (-1)
                ·linarith only[f11,f13,f20_1,f21,f6,h295,h347,h348]
                ·obtain h349|h349:=lt_or_ge x3 2
                 ·linarith only[bad,f10,f13,f16,f20_1,f21,f31_1,f3_1,f4,f9,h346,h349]
                 ·linarith only[bad,f10,f13,f16,f19_1,f31,f3_1,f4,f9,h346,h348,h349]
               ·obtain h350|h350:=lt_or_ge x1 5
                ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h295,h347,h350]
                ·obtain h351|h351:=lt_or_ge t 6
                 ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f21,f3_1,f9,h295,h350,h351]
                 ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h295,h351]
         ·obtain h352|h352:=lt_or_ge x4 1
          ·linarith only[f32_1,h326,h352]
          ·linarith only[bad,f10,f13,f16,f19_1,f21,f32,f4_1,f6_1,f9,f97,h352]
         ·obtain h353|h353:=lt_or_ge x1 4
          ·linarith only[f11,f13,f21,f97,g2_1,h295,h353]
          ·obtain h354|h354:=lt_or_ge t 5
           ·obtain h355|h355:=lt_or_ge ρ (-1)
            ·linarith only[f11,f13,f20_1,f21,f6,h295,h354,h355]
            ·obtain h356|h356:=lt_or_ge x3 2
             ·linarith only[f13,f20_1,f21,f31_1,f97,g2,h353,h356]
             ·linarith only[bad,f10,f111,f13,f15,f19_1,f9,g1,g4,h353,h354,h355,h356]
           ·obtain h357|h357:=lt_or_ge x1 5
            ·linarith only[bad,f10,f11,f15,f19_1,f21,f3_1,f6_1,f9,g2_1,h295,h354,h357]
            ·obtain h358|h358:=lt_or_ge t 6
             ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f21,f3_1,f9,h295,h357,h358]
             ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h295,h358]
         ·linarith only[f20_1,f97]
         ·linarith only[f19_1,f97]
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain h359|h359:=lt_or_ge x5 0
    ·linarith only[f13,f19,f20,f26,f33_1,f6,f7,h359]
    ·obtain h360|h360:=lt_or_ge x6 0
     ·linarith only[f35_1,h359,h360]
     ·obtain h361|h361:=lt_or_ge x5 1
      ·obtain h362|h362:=lt_or_ge ρ 0
       ·obtain h363|h363:=lt_or_ge a 2
        ·linarith only[f26,f8,h362,h363]
        ·linarith only[f13,f19,f20,f26,f33_1,f6,h361,h363]
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f5,f6_1,f9,h359,h362]
      ·obtain h364|h364:=lt_or_ge x4 1
       ·linarith only[bad,f10,f13,f15,f20_1,f32_1,f33,f5,f6,f8,f9,h361,h364]
       ·obtain h365|h365:=lt_or_ge x3 2
        ·linarith only[bad,f10,f15,f20_1,f21,f31_1,f32,f4_1,f6_1,f8,f9,h364,h365]
        ·linarith only[bad,f10,f13,f15,f20_1,f21,f31,f4_1,f8,f9,h365]
   ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f5,f7,f9]
 ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
  ·linarith only[f26_1,f43]
  ·linarith only[f19,f26,f43,f6,f7]
  ·linarith only[f14,f26_1,f43,f7]
  ·linarith only[f14,f19,f26_1,f43,f7]
  ·linarith only[f19_1,f26,f26_1,f43,f6,f7]
  ·linarith only[f14,f19,f26,f26_1,f43,f6,f7]
  ·linarith only[bad,f10,f14,f15,f19_1,f26,f33,f43,f4_1,f5,f6_1,f9]
  ·obtain f42|f42|f42|f42|f42|f42|f42|f42:=f42
   ·linarith only[f26_1,f42]
   ·linarith only[f19,f26,f42,f6,f7]
   ·linarith only[f14,f26_1,f42,f7]
   ·linarith only[f14,f19,f26_1,f42,f7]
   ·linarith only[f19_1,f26,f26_1,f42,f6,f7]
   ·linarith only[f14,f19,f26,f26_1,f42,f6,f7]
   ·linarith only[bad,f10,f14,f15,f19_1,f26,f42,f4_1,f5,f6_1,f9]
   ·obtain h366|h366:=lt_or_ge x4 1
    ·linarith only[f19,f26,f32_1,f6,f7,h366]
    ·linarith only[bad,f10,f14,f15,f16,f19_1,f26,f32,f4_1,f6_1,f9,h366]
theorem bpSdeep3k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  194756*((8*a+20*ρ-8*τ))+2441952*(H)-305243*(y)-2441934*(τ)+3220957*(ucQ76 2 τ)+5679*(i)+426875*(m)-314632*((a%2))+2177929:=by
 have hL:=bpLdeep3k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep1 s dv info lev)
 linarith only[hL]
theorem bpLdeep3k2 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) (hh:bpHdeep2 H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ) :
 0 ≤ 2441952*H+1558048*a+5679*i+426875*m-314632*x0-728414*xA+3220957*xC-305243*y+3895120*ρ-3999982*τ:=by
 obtain ⟨_,_,⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f36,f36_1⟩,f97,_,⟨f110,f110_1⟩,⟨f111,_⟩,f112,⟨f113,f113_1⟩,_,_,_,_,_,_,_,_,⟨_,g2_1⟩,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2441952*H-1558048*a-5679*i-426875*m+314632*x0+728414*xA-3220957*xC+305243*y-3895120*ρ+3999982*τ-1 := by clear * - bad0;omega
 obtain f21|f21|f21|f21:=f21
 ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f22|f22:=f22
   ·linarith only[f21,f22]
   ·obtain h1|h1:=lt_or_ge t 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[bad,f10,f13,f15,f20_1,f21,f22,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,h1]
    ·obtain h2|h2:=lt_or_ge x1 1
     ·linarith only[bad,f10,f15,f20_1,f21,f22,f27,f4_1,f6_1,f9,g2_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge t 2
      ·obtain h4|h4:=lt_or_ge x2 1
       ·linarith only[f36_1,h1,h4]
       ·linarith only[f36,h3,h4]
      ·obtain h5|h5:=lt_or_ge x1 2
       ·linarith only[bad,f10,f15,f20_1,f21,f22,f27,f3_1,f6_1,f9,g2_1,h3,h5]
       ·obtain h6|h6:=lt_or_ge t 3
        ·linarith only[bad,f10,f111,f13,f15,f20_1,f21,f22,f27,f3_1,f9,h5,h6]
        ·linarith only[bad,f10,f13,f15,f20_1,f21,f22,f27,f4_1,f6_1,f9,h6]
  ·linarith only[f20,f21]
 ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
  ·obtain h7|h7:=lt_or_ge t 1
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f26_1,f5,f7,f9]
    ·linarith only[f13,f20_1,f6,f7,h7]
   ·obtain h8|h8:=lt_or_ge x2 1
    ·linarith only[f36_1,h7,h8]
    ·linarith only[bad,f10,f14,f15,f16,f19_1,f26,f26_1,f36,f5,f6_1,f9,h8]
  ·obtain h9|h9:=lt_or_ge x2 1
   ·linarith only[f13,f19,f26,f36_1,f6,h9]
   ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
    ·obtain h10|h10:=lt_or_ge x3 1
     ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f21,f27,f36,f4_1,f6_1,f9,h10,h9]
     ·linarith only[f110,f97,h10]
    ·obtain h11|h11:=lt_or_ge x3 2
     ·linarith only[f110_1,f97,h11]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f110,f17,h11]
      ·obtain h12|h12:=lt_or_ge x3 3
       ·linarith only[f110_1,f17,h12]
       ·linarith only[bad,f10,f110,f13,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h12,h9]
      ·linarith only[bad,f10,f110,f13,f17,f19_1,f21,f27,f36,f4_1,f6_1,f9,h11,h9]
    ·linarith only[f36,f97,h9]
    ·obtain h13|h13:=lt_or_ge x2 2
     ·linarith only[f36_1,f97,h13]
     ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h13]
    ·obtain h14|h14:=lt_or_ge x1 1
     ·obtain h15|h15:=lt_or_ge ρ 1
      ·linarith only[bad,f10,f15,f19_1,f21,f27,f3,f36,f4_1,f6_1,f9,h14,h15,h9]
      ·obtain f17|f17|f17:=f17
       ·linarith only[bad,f10,f16,f17,f19_1,f27,f3,f36,f4_1,f6_1,f9,h14,h15,h9]
       ·linarith only[bad,f10,f14,f16,f17,f19_1,f27,f3,f36,f4_1,f6_1,f9,h14,h9]
       ·linarith only[bad,f10,f14,f17,f19_1,f27,f3,f36,f4_1,f6_1,f9,h14,h15,h9]
     ·obtain h16|h16:=lt_or_ge ρ 1
      ·linarith only[bad,f10,f15,f19,f21,f27,f36,f4_1,f6_1,f9,f97,h16,h9]
      ·obtain f17|f17|f17:=f17
       ·obtain h17|h17:=lt_or_ge x3 2
        ·linarith only[bad,f10,f110_1,f15,f19_1,f27,f36,f3_1,f6_1,f9,f97,h14,h16,h17,h9]
        ·linarith only[f110,f17,h17]
       ·linarith only[bad,f10,f16,f17,f19_1,f21,f27,f36,f3_1,f6_1,f9,f97,h14,h9]
       ·linarith only[bad,f10,f17,f19_1,f21,f27,f36,f3_1,f6_1,f9,f97,h14,h16,h9]
    ·obtain h18|h18:=lt_or_ge x1 2
     ·linarith only[f19_1,f97,g2_1,h18]
     ·obtain h19|h19:=lt_or_ge t 3
      ·linarith only[f13,f6,f97,h19]
      ·obtain h20|h20:=lt_or_ge x2 2
       ·linarith only[f36_1,h19,h20]
       ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h20]
    ·obtain f17|f17|f17:=f17
     ·obtain h21|h21:=lt_or_ge x3 2
      ·obtain h22|h22:=lt_or_ge x4 1
       ·linarith only[bad,f10,f110_1,f113_1,f15,f19_1,f27,f36,f4_1,f6_1,f9,f97,h21,h22,h9]
       ·linarith only[bad,f10,f110_1,f113,f13,f15,f19_1,f27,f4_1,f9,f97,h21,h22]
      ·linarith only[f110,f17,h21]
     ·obtain h23|h23:=lt_or_ge x3 3
      ·linarith only[f110_1,f17,h23]
      ·linarith only[bad,f10,f110,f13,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h23,h9]
     ·linarith only[bad,f10,f13,f17,f19_1,f21,f27,f36,f4_1,f6_1,f9,f97,h9]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f27,f4_1,f9,f97]
    ·linarith only[f19,f97]
    ·linarith only[f19_1,f97]
 ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f22|f22:=f22
   ·linarith only[f20,f22]
   ·obtain h24|h24:=lt_or_ge t 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,h24]
    ·obtain h25|h25:=lt_or_ge x1 1
     ·linarith only[bad,f10,f112,f15,f20_1,f21,f27,f3,f4_1,f6_1,f9,h24,h25]
     ·obtain h26|h26:=lt_or_ge t 2
      ·obtain h27|h27:=lt_or_ge x2 1
       ·linarith only[f36_1,h24,h27]
       ·linarith only[f36,h26,h27]
      ·obtain h28|h28:=lt_or_ge x1 2
       ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3_1,f6_1,f9,g2_1,h26,h28]
       ·obtain h29|h29:=lt_or_ge t 3
        ·linarith only[bad,f10,f111,f13,f15,f20,f20_1,f22,f27,f3_1,f9,h28,h29]
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f27,f4_1,f6_1,f9,h29]
  ·obtain h30|h30:=lt_or_ge x2 1
   ·linarith only[f13,f20_1,f36_1,f6,f7,h30]
   ·obtain h31|h31:=lt_or_ge x3 1
    ·linarith only[f110_1,f20,h31]
    ·linarith only[bad,f10,f110,f13,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h30,h31]
 ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f22|f22:=f22
   ·linarith only[f20,f22]
   ·obtain h32|h32:=lt_or_ge t 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,h32]
    ·obtain h33|h33:=lt_or_ge x1 1
     ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3,f4_1,f6_1,f9,h32,h33]
     ·obtain h34|h34:=lt_or_ge x0 1
      ·obtain h35|h35:=lt_or_ge x2 1
       ·linarith only[f36_1,h32,h35]
       ·linarith only[bad,f10,f112,f13,f15,f20_1,f21,f27,f36,f6_1,f9,h34,h35]
      ·obtain h36|h36:=lt_or_ge t 2
       ·linarith only[f13,f19,f3_1,f6,h33,h34,h36]
       ·linarith only[bad,f10,f112,f13,f15,f20_1,f21,f27,f4_1,f6_1,f9,h36]
  ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f27,f5,f7,f9]
theorem bpSdeep3k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  194756*((8*a+20*ρ-8*τ))+2441952*(H)-305243*(y)-2441934*(τ)+3220957*(ucQ76 2 τ)+5679*(i)+426875*(m)-314632*((a%2))-728414*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bpLdeep3k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep2 s dv info lev)
 linarith only[hL]
theorem bpLdeep3k3 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHdeep3 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0 ≤ 2441952*H+1558048*a+5679*i+426875*m-314632*x0+3220957*xC-305243*y+3895120*ρ-3999982*τ-393693:=by
 obtain ⟨_,_,_,⟨f6,f6_1⟩,_,f9,f10,_,f13,f14,f15,f16,⟨f19,f19_1⟩,_,⟨f22,f22_1⟩,⟨f25,f25_1⟩,_,_,_,_,_,_,_,_,_,_,_,_,⟨g1,_⟩,_,_,_,_,⟨_,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2441952*H-1558048*a-5679*i-426875*m+314632*x0-3220957*xC+305243*y-3895120*ρ+3999982*τ+393692 := by clear * - bad0;omega
 obtain h1|h1:=lt_or_ge x2 1
 ·linarith only[f13,f19,f22,f25_1,f6,h1]
 ·linarith only[bad,f10,f14,f15,f16,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,h1]
theorem bpSdeep3k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  194756*((8*a+20*ρ-8*τ))+2441952*(H)-305243*(y)-2441934*(τ)+3220957*(ucQ76 2 τ)+5679*(i)+426875*(m)-314632*((a%2))-393693:=by
 have hL:=bpLdeep3k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep3 s dv info lev)
 linarith only[hL]
theorem bpLdeep3k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 2441952*H+1558048*a+5679*i+426875*m-314632*x0+3220957*xC-305243*y+3895120*ρ-3999982*τ:=by
 obtain ⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,_,f24,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f37,f37_1⟩,_,_,_,f44,f45,f97,_,_,⟨f111,_⟩,_,⟨_,f113_1⟩,⟨_,f114_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,⟨g4,g4_1⟩,⟨g5,_⟩,_,_,⟨_,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2441952*H-1558048*a-5679*i-426875*m+314632*x0-3220957*xC+305243*y-3895120*ρ+3999982*τ-1 := by clear * - bad0;omega
 obtain f31|f31|f31:=f31
 ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
  ·linarith only[bad,f10,f13,f15,f19,f31,f44,f5,f7,f9]
  ·linarith only[f13,f19,f44,f6,f7]
  ·obtain h1|h1:=lt_or_ge x6 0
   ·linarith only[f13,f14,f19,f35_1,f44,f6,f7,h1]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f10,f13,f15,f19,f20,f31,f5,f7,f9]
    ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
     ·linarith only[bad,f10,f13,f15,f19,f24,f31,f5,f7,f9]
     ·obtain h2|h2:=lt_or_ge x7 0
      ·linarith only[f37_1,h1,h2]
      ·obtain h3|h3:=lt_or_ge x0 1
       ·obtain h4|h4:=lt_or_ge a 1
        ·linarith only[bad,f10,f13,f15,f20,f24,f35,f6_1,f9,h1,h3,h4]
        ·linarith only[bad,f10,f13,f15,f19,f31,f44,f9,h3,h4]
       ·linarith only[bad,f10,f13,f15,f19,f31,f44,f5,f9,h3]
     ·obtain h5|h5:=lt_or_ge x7 0
      ·linarith only[f37_1,h1,h5]
      ·obtain h6|h6:=lt_or_ge a 1
       ·linarith only[bad,f10,f13,f15,f20,f24,f31,f35,f6_1,f9,h1,h6]
       ·linarith only[bad,f10,f13,f15,f19,f24,f31,f44,f9,h6]
     ·linarith only[f14,f24,f44,f8]
  ·linarith only[f14,f19,f44,f7,f8]
  ·linarith only[f13,f19_1,f44,f6,f7,f8]
  ·linarith only[f13,f14,f19,f44,f6,f7,f8]
  ·obtain f20|f20:=f20
   ·linarith only[bad,f10,f13,f15,f19,f20,f31,f5,f7,f9]
   ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
    ·linarith only[bad,f10,f13,f14,f15,f19,f31,f45,f5,f9]
    ·linarith only[f13,f19,f45,f6,f7]
    ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
     ·linarith only[bad,f10,f13,f15,f19,f24,f31,f5,f7,f9]
     ·obtain h7|h7:=lt_or_ge x6 0
      ·linarith only[f35_1,f44,h7]
      ·obtain h8|h8:=lt_or_ge x7 0
       ·linarith only[f37_1,h7,h8]
       ·obtain h9|h9:=lt_or_ge x0 1
        ·obtain h10|h10:=lt_or_ge a 1
         ·linarith only[bad,f10,f13,f15,f20,f24,f44,f6_1,f9,h10,h9]
         ·linarith only[bad,f10,f13,f15,f19,f31,f45,f9,h10,h9]
        ·linarith only[bad,f10,f13,f15,f19,f31,f45,f5,f9,h9]
     ·obtain h11|h11:=lt_or_ge x6 0
      ·linarith only[f35_1,f44,h11]
      ·obtain h12|h12:=lt_or_ge x7 0
       ·linarith only[f37_1,h11,h12]
       ·obtain h13|h13:=lt_or_ge a 1
        ·linarith only[bad,f10,f13,f14,f15,f20,f24,f44,f6_1,f9,h13]
        ·linarith only[bad,f10,f13,f15,f19,f24,f31,f45,f9,h13]
     ·linarith only[f14,f24,f45,f8]
    ·linarith only[f14,f19,f45,f7,f8]
    ·linarith only[f13,f20,f45,f6,f7,f8]
    ·linarith only[f13,f14,f44,f45,f6,f7,f8]
    ·obtain h14|h14:=lt_or_ge x7 0
     ·linarith only[f37_1,f45,h14]
     ·obtain h15|h15:=lt_or_ge a 3
      ·obtain h16|h16:=lt_or_ge x1 1
       ·obtain h17|h17:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f15,f20,f44,f5,f6,f9,g9,gC,h17]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f14,f15,f20,f24,f4_1,f6_1,f9,g2_1,h16,h17]
         ·obtain h18|h18:=lt_or_ge x4 0
          ·linarith only[bad,f10,f15,f20,f24,f3,f33_1,f44,f4_1,f6_1,f9,h16,h18]
          ·linarith only[bad,f10,f15,f20,f24,f33,f4_1,f6_1,f9,g2_1,h16,h17,h18]
         ·linarith only[bad,f10,f14,f15,f20,f24,f3,f35,f45,f6_1,f9,h16,h17]
         ·linarith only[f14,f24,f8,h15]
       ·obtain h19|h19:=lt_or_ge x4 0
        ·linarith only[bad,f10,f16,f20,f31,f33_1,f35,f3_1,f45,f6_1,f9,h15,h16,h19]
        ·obtain h20|h20:=lt_or_ge x2 1
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f4,f9,gdv,h16,h20]
         ·linarith only[bad,f10,f11,f13,f16,f20,f33,f3_1,f9,h15,h16,h19,h20]
      ·obtain h21|h21:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,h15,h21]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f9,f97,h21]
        ·obtain h22|h22:=lt_or_ge x1 2
         ·linarith only[bad,f10,f16,f20,f3,f44,f4_1,f6_1,f9,f97,h21,h22]
         ·obtain h23|h23:=lt_or_ge x2 2
          ·linarith only[f11_1,f97,h23]
          ·linarith only[bad,f10,f11,f13,f16,f20,f31,f35,f3_1,f45,f6_1,f9,h22,h23]
        ·linarith only[f97,h21]
        ·obtain h24|h24:=lt_or_ge x1 3
         ·linarith only[bad,f10,f15,f16,f20,f31,f4_1,f6_1,f9,f97,g2_1,h24]
         ·obtain h25|h25:=lt_or_ge x5 2
          ·linarith only[f34_1,f97,h25]
          ·linarith only[bad,f10,f13,f15,f16,f20,f31,f34,f4_1,f6_1,f9,h25]
        ·obtain h26|h26:=lt_or_ge x4 0
         ·obtain h27|h27:=lt_or_ge xC 1
          ·linarith only[f14,f16,f19,f33_1,h15,h26,h27]
          ·linarith only[bad,f10,f20,f31,f35,f3_1,f45,f6_1,f9,f97,g2_1,h21,h27]
         ·linarith only[bad,f10,f15,f20,f31,f33,f3_1,f6_1,f9,f97,g2_1,h21,h26]
        ·obtain h28|h28:=lt_or_ge t 3
         ·linarith only[f13,f6,f97,h28]
         ·obtain h29|h29:=lt_or_ge x1 3
          ·linarith only[bad,f10,f15,f16,f20,f3,f31,f4_1,f6_1,f9,h28,h29]
          ·obtain h30|h30:=lt_or_ge x5 2
           ·linarith only[f34_1,h28,h30]
           ·linarith only[bad,f10,f13,f15,f16,f20,f31,f34,f4_1,f6_1,f9,h30]
        ·linarith only[bad,f10,f13,f16,f20,f35,f45,f4_1,f6_1,f9,f97,h21]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4_1,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f20,f97]
    ·obtain h31|h31:=lt_or_ge x6 0
     ·linarith only[f35_1,f44,h31]
     ·obtain h32|h32:=lt_or_ge a 3
      ·obtain h33|h33:=lt_or_ge x1 1
       ·obtain h34|h34:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f15,f20,f44,f5,f6,f9,g9,gC,h34]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f15,f20,f24,f3,f31,f4_1,f6_1,f9,h33,h34]
         ·obtain h35|h35:=lt_or_ge x4 0
          ·linarith only[bad,f10,f15,f20,f24,f33_1,f35,f4_1,f6_1,f9,g2_1,h31,h33,h35]
          ·linarith only[bad,f10,f15,f20,f24,f33,f4_1,f6_1,f9,g2_1,h33,h34,h35]
         ·linarith only[bad,f10,f14,f15,f20,f24,f3,f44,f6_1,f9,h33,h34]
         ·linarith only[f14,f24,f8,h32]
       ·obtain h36|h36:=lt_or_ge x4 0
        ·linarith only[bad,f10,f16,f20,f31,f33_1,f3_1,f44,f6_1,f9,h32,h33,h36]
        ·obtain h37|h37:=lt_or_ge x2 1
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f4,f9,gdv,h33,h37]
         ·linarith only[bad,f10,f11,f13,f16,f20,f33,f3_1,f9,h32,h33,h36,h37]
      ·obtain h38|h38:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,h32,h38]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f9,f97,h38]
        ·obtain h39|h39:=lt_or_ge x1 2
         ·linarith only[bad,f10,f16,f20,f3,f35,f4_1,f6_1,f9,f97,h31,h38,h39]
         ·obtain h40|h40:=lt_or_ge x2 2
          ·linarith only[f11_1,f97,h40]
          ·linarith only[bad,f10,f11,f13,f16,f20,f31,f35,f3_1,f6_1,f9,h31,h39,h40]
        ·linarith only[f97,h38]
        ·obtain h41|h41:=lt_or_ge x1 3
         ·linarith only[bad,f10,f15,f16,f20,f3,f31,f4_1,f6_1,f9,f97,h41]
         ·obtain h42|h42:=lt_or_ge x5 2
          ·linarith only[f34_1,f97,h42]
          ·linarith only[bad,f10,f13,f15,f16,f20,f31,f34,f4_1,f6_1,f9,h42]
        ·obtain h43|h43:=lt_or_ge x4 0
         ·obtain h44|h44:=lt_or_ge xC 1
          ·linarith only[f14,f16,f19,f33_1,h32,h43,h44]
          ·linarith only[bad,f10,f20,f31,f3_1,f44,f6_1,f9,f97,g2_1,h38,h44]
         ·linarith only[bad,f10,f15,f20,f31,f33,f3_1,f6_1,f9,f97,g2_1,h38,h43]
        ·obtain h45|h45:=lt_or_ge t 3
         ·linarith only[f13,f6,f97,h45]
         ·obtain h46|h46:=lt_or_ge x1 3
          ·linarith only[bad,f10,f15,f16,f20,f3,f31,f4_1,f6_1,f9,h45,h46]
          ·obtain h47|h47:=lt_or_ge x5 2
           ·linarith only[f34_1,h45,h47]
           ·linarith only[bad,f10,f13,f15,f16,f20,f31,f34,f4_1,f6_1,f9,h47]
        ·linarith only[bad,f10,f13,f16,f20,f44,f4_1,f6_1,f9,f97,h38]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4_1,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f20,f97]
  ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
   ·linarith only[bad,f10,f13,f15,f19,f31,f45,f5,f7,f9]
   ·linarith only[f13,f19,f45,f6,f7]
   ·obtain h48|h48:=lt_or_ge x7 0
    ·linarith only[f13,f14,f19,f37_1,f44,f45,f6,f7,h48]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f13,f15,f19,f20,f31,f5,f7,f9]
     ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
      ·linarith only[bad,f10,f13,f15,f19,f24,f31,f5,f7,f9]
      ·obtain h49|h49:=lt_or_ge x0 1
       ·obtain h50|h50:=lt_or_ge a 1
        ·linarith only[bad,f10,f13,f15,f20,f24,f35,f37,f6_1,f9,h48,h49,h50]
        ·linarith only[bad,f10,f13,f15,f19,f31,f45,f9,h49,h50]
       ·linarith only[bad,f10,f13,f15,f19,f31,f45,f5,f9,h49]
      ·obtain h51|h51:=lt_or_ge a 1
       ·linarith only[bad,f10,f13,f15,f20,f24,f31,f35,f37,f6_1,f9,h48,h51]
       ·linarith only[bad,f10,f13,f15,f19,f24,f31,f45,f9,h51]
      ·linarith only[f14,f24,f45,f8]
   ·linarith only[f14,f19,f45,f7,f8]
   ·linarith only[f13,f19_1,f45,f6,f7,f8]
   ·linarith only[f13,f14,f19,f45,f6,f7,f8]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f10,f13,f15,f19,f20,f31,f5,f7,f9]
    ·obtain h52|h52:=lt_or_ge x7 0
     ·linarith only[f37_1,f45,h52]
     ·obtain h53|h53:=lt_or_ge a 3
      ·obtain h54|h54:=lt_or_ge x1 1
       ·obtain h55|h55:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f14,f15,f20,f35,f37,f5,f6,f9,h52,h55]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f14,f15,f20,f24,f4_1,f6_1,f9,g2_1,h54,h55]
         ·obtain h56|h56:=lt_or_ge x4 0
          ·linarith only[bad,f10,f15,f20,f24,f33_1,f35,f45,f4_1,f6_1,f9,g2_1,h54,h56]
          ·linarith only[bad,f10,f15,f20,f24,f33,f4_1,f6_1,f9,g2_1,h54,h55,h56]
         ·linarith only[bad,f10,f14,f15,f20,f24,f3,f35,f45,f6_1,f9,h54,h55]
         ·linarith only[f14,f24,f8,h53]
       ·obtain h57|h57:=lt_or_ge x4 0
        ·linarith only[bad,f10,f16,f20,f31,f33_1,f35,f37,f3_1,f6_1,f9,h52,h53,h54,h57]
        ·obtain h58|h58:=lt_or_ge x2 1
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f4,f9,gdv,h54,h58]
         ·linarith only[bad,f10,f11,f13,f16,f20,f33,f3_1,f9,h53,h54,h57,h58]
      ·obtain h59|h59:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,h53,h59]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f9,f97,h59]
        ·obtain h60|h60:=lt_or_ge x1 2
         ·linarith only[bad,f10,f16,f20,f3,f35,f45,f4_1,f6_1,f9,f97,h59,h60]
         ·obtain h61|h61:=lt_or_ge x2 2
          ·linarith only[f11_1,f97,h61]
          ·linarith only[bad,f10,f11,f13,f16,f20,f31,f35,f3_1,f45,f6_1,f9,h60,h61]
        ·linarith only[f97,h59]
        ·obtain h62|h62:=lt_or_ge x1 3
         ·linarith only[bad,f10,f15,f16,f20,f31,f4_1,f6_1,f9,f97,g2_1,h62]
         ·obtain h63|h63:=lt_or_ge x5 2
          ·linarith only[f34_1,f97,h63]
          ·linarith only[bad,f10,f13,f15,f16,f20,f31,f34,f4_1,f6_1,f9,h63]
        ·obtain h64|h64:=lt_or_ge x4 0
         ·obtain h65|h65:=lt_or_ge xC 1
          ·linarith only[f14,f16,f19,f33_1,h53,h64,h65]
          ·linarith only[bad,f10,f20,f31,f35,f37,f3_1,f6_1,f9,f97,g2_1,h52,h59,h65]
         ·linarith only[bad,f10,f15,f20,f31,f33,f3_1,f6_1,f9,f97,g2_1,h59,h64]
        ·obtain h66|h66:=lt_or_ge t 3
         ·linarith only[f13,f6,f97,h66]
         ·obtain h67|h67:=lt_or_ge x1 3
          ·linarith only[bad,f10,f15,f16,f20,f3,f31,f4_1,f6_1,f9,h66,h67]
          ·obtain h68|h68:=lt_or_ge x5 2
           ·linarith only[f34_1,h66,h68]
           ·linarith only[bad,f10,f13,f15,f16,f20,f31,f34,f4_1,f6_1,f9,h68]
        ·linarith only[bad,f10,f13,f16,f20,f35,f45,f4_1,f6_1,f9,f97,h59]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4_1,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f20,f97]
   ·obtain h69|h69:=lt_or_ge x3 1
    ·obtain h70|h70:=lt_or_ge x4 (-1)
     ·obtain h71|h71:=lt_or_ge xC 1
      ·linarith only[f14,f16,f19,f33_1,f7,h70,h71]
      ·obtain h72|h72:=lt_or_ge x2 2
       ·linarith only[f11_1,f14,f19,f33_1,f7,h70,h72]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f11,f17,h72]
        ·linarith only[bad,f10,f12_1,f13,f16,f17,f19,f31,f4_1,f9,h69]
        ·linarith only[bad,f10,f11,f12_1,f13,f17,f19,f31,f4_1,f9,h69,h72]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f10,f13,f15,f19,f20,f31,f5,f7,f9]
      ·obtain h73|h73:=lt_or_ge a 2
       ·obtain h74|h74:=lt_or_ge t 1
        ·obtain h75|h75:=lt_or_ge x7 0
         ·linarith only[f13,f19,f33,f44,f45,f6,f7,h70,h75]
         ·linarith only[bad,f10,f13,f15,f20,f35,f37,f5,f6,f9,g9,gC,h74,h75]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f14,f15,f20,f24,f5,f6_1,f9,h73,h74]
         ·obtain h76|h76:=lt_or_ge x5 1
          ·linarith only[f34_1,h74,h76]
          ·linarith only[bad,f10,f15,f20,f24,f33,f34,f5,f6_1,f9,h70,h73,h76]
         ·obtain h77|h77:=lt_or_ge x1 1
          ·linarith only[bad,f10,f14,f15,f20,f24,f3,f33,f6_1,f9,h70,h74,h77]
          ·linarith only[g2,h73,h77]
         ·linarith only[f14,f24,f8,h73]
       ·obtain h78|h78:=lt_or_ge x1 1
        ·linarith only[g2_1,h73,h78]
        ·obtain h79|h79:=lt_or_ge x5 1
         ·linarith only[f13,f19,f34_1,f6,h73,h79]
         ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
          ·linarith only[bad,f10,f13,f15,f20,f31,f34,f4_1,f6_1,f9,f97,h79]
          ·obtain h80|h80:=lt_or_ge x1 2
           ·linarith only[bad,f10,f16,f20,f34,f4_1,f6_1,f9,f97,g2_1,g5,h70,h79,h80]
           ·obtain h81|h81:=lt_or_ge x2 2
            ·linarith only[f11_1,f97,h81]
            ·linarith only[bad,f10,f11,f13,f16,f20,f31,f33,f4_1,f9,h70,h81]
          ·linarith only[f34,f97,h79]
          ·obtain h82|h82:=lt_or_ge x1 3
           ·linarith only[bad,f10,f15,f16,f20,f31,f4_1,f6_1,f9,f97,g2_1,h82]
           ·obtain h83|h83:=lt_or_ge x5 2
            ·linarith only[f34_1,f97,h83]
            ·linarith only[bad,f10,f13,f15,f16,f20,f31,f34,f4_1,f6_1,f9,h83]
          ·obtain h84|h84:=lt_or_ge x3 0
           ·linarith only[bad,f10,f15,f19,f31,f3_1,f9,f97,g4_1,g9,gC,h78,h84]
           ·obtain h85|h85:=lt_or_ge x4 0
            ·obtain h86|h86:=lt_or_ge xC 1
             ·linarith only[bad,f10,f113_1,f16,f19,f31,f9,g1,h73,h78,h85,h86]
             ·linarith only[bad,f10,f20,f31,f33,f34,f3_1,f6_1,f9,f97,h70,h78,h79,h86]
            ·linarith only[bad,f10,f15,f20,f33,f34,f3_1,f6_1,f9,f97,g4,h78,h79,h84,h85]
          ·obtain h87|h87:=lt_or_ge t 3
           ·linarith only[f13,f6,f97,h87]
           ·obtain h88|h88:=lt_or_ge x1 3
            ·linarith only[bad,f10,f15,f16,f20,f3,f31,f4_1,f6_1,f9,h87,h88]
            ·obtain h89|h89:=lt_or_ge x5 2
             ·linarith only[f34_1,h87,h89]
             ·linarith only[bad,f10,f13,f15,f16,f20,f31,f34,f4_1,f6_1,f9,h89]
          ·linarith only[bad,f10,f13,f16,f20,f33,f34,f4_1,f6_1,f9,f97,h70,h79]
          ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4_1,f9,f97]
          ·linarith only[f19,f97]
          ·linarith only[f20,f97]
    ·obtain h90|h90:=lt_or_ge x2 3
     ·obtain f20|f20:=f20
      ·linarith only[bad,f10,f12,f13,f15,f19_1,f20,f5,f7,f9,h69]
      ·obtain f17|f17|f17:=f17
       ·obtain h91|h91:=lt_or_ge x2 2
        ·obtain h92|h92:=lt_or_ge x7 0
         ·linarith only[f11_1,f12,f13,f19,f44,f45,f6,f7,h69,h91,h92]
         ·linarith only[bad,f10,f11_1,f12,f13,f15,f20,f35,f37,f4_1,f6_1,f9,h69,h91,h92]
        ·linarith only[f11,f17,h91]
       ·linarith only[f11_1,f17,h90]
       ·linarith only[bad,f10,f11_1,f12,f13,f17,f20,f5,f7,f9,h69,h90]
     ·obtain h93|h93:=lt_or_ge x7 (-2)
      ·obtain f18|f18|f18:=f18
       ·linarith only[f13,f14,f18,f19,f44,f45,f6,f7,h93]
       ·linarith only[bad,f10,f13,f16,f18,f19,f31,f5,f7,f9]
       ·linarith only[bad,f10,f13,f18,f19,f31,f44,f45,f5,f6,f7,f9,h93]
      ·obtain f20|f20:=f20
       ·linarith only[f11,f20,h90]
       ·obtain h94|h94:=lt_or_ge t 1
        ·linarith only[bad,f10,f11,f13,f16,f20,f35,f37,f5,f6,f9,h90,h93,h94]
        ·obtain h95|h95:=lt_or_ge x1 1
         ·linarith only[bad,f10,f11,f16,f20,f31,f4_1,f6_1,f9,g2_1,h90,h94,h95]
         ·obtain h96|h96:=lt_or_ge x5 1
          ·linarith only[f34_1,h94,h96]
          ·linarith only[bad,f10,f12,f13,f16,f20,f31,f34,f4_1,f6_1,f9,h69,h96]
 ·obtain f20|f20:=f20
  ·obtain h97|h97:=lt_or_ge x5 1
   ·linarith only[bad,f10,f111,f114_1,f13,f14,f15,f19,f20,f5,f9,h97]
   ·obtain h98|h98:=lt_or_ge x7 1
    ·linarith only[bad,f10,f15,f19,f20,f31,f34,f5,f6_1,f9,g8_1,h97,h98]
    ·obtain h99|h99:=lt_or_ge x3 0
     ·obtain h100|h100:=lt_or_ge x4 2
      ·linarith only[f12_1,f19,f31,f33_1,f34,f6_1,f8,h100,h97,h99]
      ·obtain h101|h101:=lt_or_ge x5 2
       ·linarith only[f12_1,f13,f33,f34_1,f6,f8,h100,h101,h99]
       ·linarith only[bad,f10,f13,f15,f19_1,f31,f34,f4_1,f6_1,f8,f9,h101]
     ·linarith only[bad,f10,f12,f13,f15,f19_1,f20,f34,f4_1,f6_1,f9,h97,h99]
  ·obtain h102|h102:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f20,f31,f5,f6,f9,h102]
   ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f8,f9,h102]
 ·obtain f20|f20:=f20
  ·obtain h103|h103:=lt_or_ge x5 1
   ·linarith only[bad,f10,f111,f114_1,f13,f14,f15,f19,f20,f5,f9,h103]
   ·linarith only[bad,f10,f13,f15,f19_1,f31,f34,f4_1,f6_1,f8,f9,h103]
  ·linarith only[bad,f10,f13,f14,f15,f20,f31,f5,f9,g9,gC]
theorem bpSdeep3k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  194756*((8*a+20*ρ-8*τ))+2441952*(H)-305243*(y)-2441934*(τ)+3220957*(ucQ76 2 τ)+5679*(i)+426875*(m)-314632*((a%2))+0:=by
 have hL:=bpLdeep3k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep4 s dv info lev)
 linarith only[hL]
theorem bpCdeep3 {j:ℕ} (lev:2≤j) :
 uAC676 ⟨194756,2441952,0,-305243,-2441934,3220957,0⟩ bpRdeep3 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=bpSdeep3k0 s div info lev
  norm_num [bpRdeep3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSdeep3k1 s div info lev
  norm_num [bpRdeep3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSdeep3k2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bpRdeep3,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bpSdeep3k3 s div info lev
  norm_num [bpRdeep3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSdeep3k4 s div info lev
  norm_num [bpRdeep3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEdeep3 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:bpRdeep3.total
  ((⟨194756,2441952,0,-305243,-2441934,3220957,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRdeep3
   3999979 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRdeep3,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
-- BPROWS77 }
end ProximityPrize.SubmissionBinaryLower.ufn.J60
