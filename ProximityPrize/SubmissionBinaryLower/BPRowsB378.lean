import ProximityPrize.SubmissionBinaryLower.BPRowsB378b
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
-- BPROWS77 {
def bpRdeep0 : Rate:=⟨6220307,3110141,7092643,1038170,107903,728414,426875⟩
theorem bpLdeep0k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 2040362*H+1959638*a+107903*i+426875*m-1038170*x0+2449287*xC-112325*y+5101380*ρ-3999981*τ+6220307:=by
 obtain ⟨_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,_,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f23,⟨f27,f27_1⟩,_,⟨f29,f29_1⟩,_,_,_,f36,f37,f97,_,⟨_,f110_1⟩,_,f112,⟨f113,f113_1⟩,⟨f114,f114_1⟩,_,f108,_,_,⟨gC,_⟩,⟨g1,g1_1⟩,_,_,_,_,_,_,⟨g8,_⟩,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2040362*H-1959638*a-107903*i-426875*m+1038170*x0-2449287*xC+112325*y-5101380*ρ+3999981*τ-6220308 := by clear * - bad0;omega
 obtain f23|f23|f23:=f23
 ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f22|f22:=f22
   ·linarith only[f22,f23]
   ·linarith only[bad,f10,f13,f14,f15,f20_1,f22,f23,f4_1,f9]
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
     ·obtain h3|h3:=lt_or_ge x8 2
      ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f4_1,f6_1,f9,g1_1,h2,h3]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h3]
       ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,g1,h3]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h3]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h3]
   ·obtain h4|h4:=lt_or_ge x3 0
    ·linarith only[f27_1,f36,h4]
    ·obtain h5|h5:=lt_or_ge x6 1
     ·linarith only[bad,f10,f114_1,f13,f15,f19,f23,f36,f5,f6,f9,h5]
     ·obtain h6|h6:=lt_or_ge x8 2
      ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f4_1,f6_1,f9,g1_1,h5,h6]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h6]
       ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,g1,h6]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h6]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h6]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f13,f19,f37,f6,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f112,f19,f23,f37,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,f19,f23,f37,f6,f7]
   ·obtain h7|h7:=lt_or_ge x4 0
    ·linarith only[f29_1,f37,h7]
    ·obtain h8|h8:=lt_or_ge x6 1
     ·linarith only[bad,f10,f114_1,f13,f15,f19,f23,f27,f29,f5,f6,f9,h7,h8]
     ·obtain h9|h9:=lt_or_ge x8 2
      ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f4_1,f6_1,f9,g1_1,h8,h9]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h9]
       ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,g1,h9]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h9]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h9]
   ·obtain h10|h10:=lt_or_ge t 1
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[bad,f10,f13,f15,f19,f20,f23,f5,f6,f9,h10]
     ·linarith only[bad,f10,f13,f15,f16,f20_1,f23,f5,f6,f9,h10]
    ·obtain h11|h11:=lt_or_ge x6 1
     ·linarith only[f114_1,h10,h11]
     ·obtain h12|h12:=lt_or_ge x8 2
      ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f4_1,f6_1,f9,g1_1,h11,h12]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h12]
       ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,g1,h12]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h12]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h12]
 ·obtain f36|f36|f36|f36|f36|f36|f36|f36:=f36
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f4_1,f5,f9]
  ·linarith only[f13,f19,f36,f6,f7]
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f5,f7,f9]
  ·linarith only[bad,f10,f13,f14,f15,f19,f36,f5,f7,f9]
  ·linarith only[bad,f10,f13,f15,f19_1,f23,f36,f5,f6,f7,f9]
  ·linarith only[bad,f10,f13,f15,f19,f23,f36,f5,f6,f7,f9]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f13,f19,f37,f6,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f7,f9]
   ·linarith only[bad,f10,f112,f14,f15,f19,f36,f37,f5,f6_1,f9]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f6,f7,f9]
   ·linarith only[f112,f13,f14,f36,f37,f6,f7]
   ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
    ·obtain h13|h13:=lt_or_ge x1 1
     ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f23,f4_1,f5,f9,h13]
     ·linarith only[f11,f97,h13]
    ·obtain h14|h14:=lt_or_ge x1 2
     ·linarith only[f11_1,f97,h14]
     ·linarith only[bad,f10,f11,f13,f16,f19_1,f23,f27,f37,f4_1,f6_1,f9,h14]
    ·obtain h15|h15:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h15]
     ·obtain h16|h16:=lt_or_ge x5 0
      ·linarith only[f113_1,f36,f97,h16]
      ·obtain h17|h17:=lt_or_ge x6 1
       ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f36,f5,f6,f9,h17]
       ·linarith only[f114,f97,h17]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97]
    ·obtain h18|h18:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h18]
     ·obtain h19|h19:=lt_or_ge x5 0
      ·linarith only[bad,f10,f113_1,f14,f16,f19_1,f23,f36,f4_1,f6_1,f9,h19]
      ·obtain h20|h20:=lt_or_ge x6 1
       ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f36,f5,f6,f9,h20]
       ·linarith only[bad,f10,f113,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,h19,h20]
    ·obtain h21|h21:=lt_or_ge x8 2
     ·linarith only[f19_1,f97,g9_1,h21]
     ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f9,g1,h21]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f36,f4_1,f6_1,f9,f97]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f9,f97]
    ·linarith only[f19,f97]
    ·linarith only[f19_1,f97]
   ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
    ·obtain h22|h22:=lt_or_ge x1 1
     ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f23,f4_1,f5,f9,h22]
     ·linarith only[f11,f97,h22]
    ·obtain h23|h23:=lt_or_ge x1 2
     ·linarith only[f11_1,f97,h23]
     ·linarith only[bad,f10,f11,f13,f16,f19_1,f23,f36,f4_1,f6_1,f9,h23]
    ·obtain h24|h24:=lt_or_ge x3 0
     ·linarith only[f27_1,f36,h24]
     ·obtain h25|h25:=lt_or_ge x5 0
      ·linarith only[f113_1,f36,f97,h25]
      ·obtain h26|h26:=lt_or_ge x6 1
       ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f27,f5,f6,f9,h24,h26]
       ·linarith only[f114,f97,h26]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97]
    ·obtain h27|h27:=lt_or_ge x3 0
     ·linarith only[f27_1,f36,h27]
     ·obtain h28|h28:=lt_or_ge x5 0
      ·linarith only[bad,f10,f113_1,f14,f16,f19_1,f23,f27,f4_1,f6_1,f9,h27,h28]
      ·obtain h29|h29:=lt_or_ge x6 1
       ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f27,f5,f6,f9,h27,h29]
       ·linarith only[bad,f10,f113,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,h28,h29]
    ·obtain h30|h30:=lt_or_ge x8 2
     ·linarith only[f19_1,f97,g9_1,h30]
     ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f9,g1,h30]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f36,f4_1,f6_1,f9,f97]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f9,f97]
    ·linarith only[f19,f97]
    ·linarith only[f19_1,f97]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f13,f19,f37,f6,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f7,f9]
   ·linarith only[bad,f10,f13,f14,f15,f19,f37,f5,f7,f9]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f6,f7,f9]
   ·linarith only[bad,f10,f13,f15,f19,f23,f37,f5,f6,f7,f9]
   ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
    ·obtain h31|h31:=lt_or_ge x1 1
     ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f23,f4_1,f5,f9,h31]
     ·linarith only[f11,f97,h31]
    ·obtain h32|h32:=lt_or_ge x1 2
     ·linarith only[f11_1,f97,h32]
     ·linarith only[bad,f10,f11,f13,f16,f19_1,f23,f27,f37,f4_1,f6_1,f9,h32]
    ·obtain h33|h33:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h33]
     ·obtain h34|h34:=lt_or_ge x5 0
      ·linarith only[f113_1,f27,f37,f97,h34]
      ·obtain h35|h35:=lt_or_ge x3 1
       ·linarith only[bad,f10,f113,f13,f15,f19_1,f23,f36,f5,f6,f9,h34,h35]
       ·linarith only[bad,f10,f13,f15,f19_1,f23,f27,f4_1,f6,f9,f97,h35]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97]
    ·obtain h36|h36:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h36]
     ·obtain h37|h37:=lt_or_ge x5 0
      ·linarith only[bad,f10,f113_1,f14,f16,f19_1,f23,f27,f37,f4_1,f6_1,f9,h37]
      ·obtain h38|h38:=lt_or_ge x3 1
       ·linarith only[bad,f10,f113,f13,f15,f19_1,f23,f36,f5,f6,f9,h37,h38]
       ·linarith only[bad,f10,f13,f15,f19_1,f23,f27,f4_1,f6_1,f9,f97,h38]
    ·obtain h39|h39:=lt_or_ge x8 2
     ·linarith only[f19_1,f97,g9_1,h39]
     ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f9,g1,h39]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f27,f37,f4_1,f6_1,f9,f97]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f9,f97]
    ·linarith only[f19,f97]
    ·linarith only[f19_1,f97]
   ·obtain h40|h40:=lt_or_ge t 1
    ·obtain h41|h41:=lt_or_ge x3 (-1)
     ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·linarith only[f13,f14,f19,f20,f36,f6,f7,h41]
      ·obtain h42|h42:=lt_or_ge ρ 1
       ·linarith only[f14,f20_1,f23,f36,f6,h41,h42]
       ·obtain f17|f17|f17:=f17
        ·obtain h43|h43:=lt_or_ge x1 2
         ·linarith only[f11_1,f13,f20_1,f36,f6,f7,h41,h42,h43]
         ·linarith only[f11,f17,h43]
        ·obtain h44|h44:=lt_or_ge x1 3
         ·linarith only[f11_1,f17,h44]
         ·obtain h45|h45:=lt_or_ge x3 (-4)
          ·obtain h46|h46:=lt_or_ge x4 (-2)
           ·obtain f108|f108|f108:=f108
            ·linarith only[f108,f13,f14,f20_1,f36,f37,f6,f7,h46]
            ·linarith only[bad,f10,f108,f13,f14,f16,f20_1,f5,f6,f9,h40]
            ·linarith only[bad,f10,f108,f13,f14,f20_1,f36,f37,f5,f6,f9,h40,h46]
           ·linarith only[f29,h45,h46]
          ·linarith only[bad,f10,f11,f13,f16,f19_1,f27,f5,f6,f9,h40,h44,h45]
        ·linarith only[bad,f10,f13,f14,f17,f20_1,f5,f6,f9,h40,h42]
     ·obtain h47|h47:=lt_or_ge x4 0
      ·linarith only[f37,h41,h47]
      ·linarith only[bad,f10,f13,f15,f19_1,f23,f27,f29,f5,f6,f9,h40,h47]
    ·obtain h48|h48:=lt_or_ge x6 1
     ·linarith only[f114_1,h40,h48]
     ·obtain h49|h49:=lt_or_ge x8 2
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h48,h49]
       ·linarith only[bad,f10,f114,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h48,h49]
       ·linarith only[f114,f97,h48]
       ·linarith only[bad,f10,f14,f15,f16,f19_1,f4_1,f6_1,f9,f97,g1_1,h49]
       ·obtain h50|h50:=lt_or_ge x8 1
        ·linarith only[bad,f10,f114,f14,f15,f16,f19_1,f4_1,f6_1,f9,g1_1,h48,h50]
        ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f6_1,f9,f97,g1,h48,h50]
       ·linarith only[f19_1,f97,g9_1,h49]
       ·linarith only[bad,f10,f114,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h48,h49]
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h48,h49]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
      ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f4_1,f9,g1,h49]
theorem bpSdeep0k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  255069*((8*a+20*ρ-8*τ))+2040362*(H)-80914*(a)-112325*(y)-1959429*(τ)+2449287*(ucQ76 2 τ)+107903*(i)+426875*(m)-1038170*((a%2))+6220307:=by
 have hL:=bpLdeep0k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep0 s dv info lev)
 linarith only[hL]
theorem bpLdeep0k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bpHdeep1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0 ≤ 2040362*H+1959638*a+107903*i+426875*m-1038170*x0+2449287*xC-112325*y+5101380*ρ-3999981*τ+3110141:=by
 obtain ⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,f21,f22,f26,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,_,⟨f35,f35_1⟩,_,_,_,f42,f43,f97,_,_,_,_,_,_,_,_,_,⟨gdv,_⟩,_,⟨g1,_⟩,⟨g2,g2_1⟩,_,_,_,_,⟨g7,g7_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2040362*H-1959638*a-107903*i-426875*m+1038170*x0-2449287*xC+112325*y-5101380*ρ+3999981*τ-3110142 := by clear * - bad0;omega
 obtain f26|⟨f26,f26_1⟩:=f26
 ·obtain f21|f21|f21|f21:=f21
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain f22|f22:=f22
    ·linarith only[f21,f22]
    ·obtain h1|h1:=lt_or_ge x1 2
     ·obtain h2|h2:=lt_or_ge x4 1
      ·obtain h3|h3:=lt_or_ge x5 0
       ·linarith only[f13,f19,f21,f26,f33_1,f6,f7,h3]
       ·obtain h4|h4:=lt_or_ge x6 0
        ·linarith only[f35_1,h3,h4]
        ·obtain h5|h5:=lt_or_ge ρ 0
         ·linarith only[f13,f19,f26,f32_1,f6,f8,h2,h5]
         ·linarith only[bad,f10,f13,f15,f20_1,f21,f33,f5,f6_1,f9,h3,h5]
      ·linarith only[bad,f10,f15,f20_1,f21,f26,f32,f4_1,f6_1,f9,g2_1,h1,h2]
     ·obtain h6|h6:=lt_or_ge x6 1
      ·linarith only[f13,f19,f21,f26,f6,g2,g7_1,h1,h6]
      ·obtain h7|h7:=lt_or_ge x3 2
       ·linarith only[f19,f21,f26,f31_1,g2,h1,h7]
       ·obtain h8|h8:=lt_or_ge x4 2
        ·linarith only[bad,f10,f13,f15,f20_1,f31,f32_1,f4_1,f6,f8,f9,h7,h8]
        ·obtain h9|h9:=lt_or_ge x6 2
         ·linarith only[f31,f32,g7_1,h7,h8,h9]
         ·obtain h10|h10:=lt_or_ge x3 3
          ·linarith only[bad,f10,f15,f19,f21,f22,f31_1,f4_1,f6_1,f9,g7,h10,h9]
          ·obtain h11|h11:=lt_or_ge x1 5
           ·linarith only[bad,f10,f13,f15,f20_1,f3,f31,f4_1,f8,f9,h10,h11]
           ·obtain h12|h12:=lt_or_ge x4 3
            ·linarith only[f13,f19,f32_1,f6,g2,h11,h12]
            ·obtain h13|h13:=lt_or_ge x5 7
             ·linarith only[bad,f10,f15,f19,f21,f22,f32,f33_1,f4_1,f6_1,f9,h12,h13]
             ·obtain h14|h14:=lt_or_ge ρ (-5)
              ·obtain h15|h15:=lt_or_ge x6 4
               ·linarith only[f13,f19,f21,f22,f6,g7_1,h14,h15]
               ·obtain h16|h16:=lt_or_ge a 16
                ·linarith only[f22,f8,h14,h16]
                ·linarith only[bad,f10,f13,f15,f20_1,f21,f22,f4_1,f9,h16]
              ·linarith only[bad,f10,f13,f15,f20_1,f21,f32,f4_1,f6_1,f9,h12,h14]
   ·linarith only[f20,f21]
  ·obtain f42|f42|f42|f42|f42|f42|f42|f42:=f42
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain h17|h17:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f13,f15,f20_1,f21,f42,f4_1,f9,h17]
     ·linarith only[bad,f10,f13,f15,f20_1,f42,f5,f7,f9,h17]
    ·linarith only[f20,f42]
   ·linarith only[f13,f19,f42,f6,f7]
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain h18|h18:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f15,f20_1,f21,f42,f4_1,f8,f9,h18]
     ·linarith only[bad,f10,f13,f15,f20,f20_1,f5,f7,f9,h18]
    ·linarith only[f20,f26,f42,f7]
   ·linarith only[f19,f26,f42,f7,f8]
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[f13,f20_1,f42,f6,f7,f8]
    ·linarith only[f13,f19_1,f20,f42,f6,f7]
   ·linarith only[f13,f19,f26,f42,f6,f7,f8]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h19|h19:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f13,f15,f20_1,f21,f43,f4_1,f9,h19]
      ·linarith only[bad,f10,f13,f15,f20_1,f42,f43,f5,f6_1,f9,h19]
     ·linarith only[f20,f43]
    ·linarith only[f13,f19,f43,f6,f7]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h20|h20:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f15,f20_1,f21,f43,f4_1,f8,f9,h20]
      ·linarith only[bad,f10,f13,f15,f20,f20_1,f42,f5,f6_1,f9,h20]
     ·linarith only[f20,f26,f43,f7]
    ·linarith only[f19,f26,f43,f7,f8]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f20_1,f43,f6,f7,f8]
     ·linarith only[f13,f19_1,f20,f43,f6,f7]
    ·linarith only[f13,f26,f42,f43,f6,f7,f8]
    ·obtain h21|h21:=lt_or_ge x1 1
     ·obtain h22|h22:=lt_or_ge x6 0
      ·linarith only[f35_1,f43,h22]
      ·obtain h23|h23:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h24|h24:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h23,h24]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f43,f5,f6_1,f9,h24]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f42,f5,f6,f9,h23]
       ·obtain h25|h25:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f3,f31_1,f33,f43,f4_1,f6_1,f9,h21,h25]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f4_1,f6_1,f9,g2_1,h21,h23]
         ·obtain h26|h26:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,h26]
          ·linarith only[bad,f10,f11,f16,f19_1,f31,f4_1,f6_1,f9,g2_1,h21,h23,h25,h26]
     ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
      ·obtain h27|h27:=lt_or_ge x2 1
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f3_1,f4_1,f9,gdv,h21,h27]
       ·linarith only[f11,f97,h27]
      ·obtain h28|h28:=lt_or_ge x2 2
       ·linarith only[f11_1,f97,h28]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f11,f17,h28]
        ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f42,f4_1,f6_1,f9]
        ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f42,f4_1,f6_1,f9,h28]
      ·obtain h29|h29:=lt_or_ge x3 0
       ·linarith only[f31_1,f42,f97,h29]
       ·obtain h30|h30:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h21,h30]
        ·linarith only[f32,f97,h30]
      ·obtain h31|h31:=lt_or_ge x1 3
       ·obtain h32|h32:=lt_or_ge x4 2
        ·linarith only[f32_1,f97,h32]
        ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h31,h32]
       ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h31]
      ·obtain h33|h33:=lt_or_ge x3 0
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[f19,f20,f26,f31_1,g2,h21,h33]
        ·obtain h34|h34:=lt_or_ge x6 0
         ·linarith only[f35_1,f43,h34]
         ·obtain h35|h35:=lt_or_ge xC 1
          ·linarith only[f16,f20_1,f26,f31_1,g2,h21,h33,h35]
          ·linarith only[bad,f10,f20_1,f26,f31_1,f33,f3_1,f43,f6_1,f9,f97,h21,h33,h35]
       ·obtain h36|h36:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h21,h36]
        ·linarith only[bad,f10,f15,f21,f26,f31,f32,f3_1,f6_1,f9,f97,h21,h33,h36]
      ·obtain h37|h37:=lt_or_ge x1 2
       ·linarith only[f19_1,f97,g2_1,h37]
       ·obtain h38|h38:=lt_or_ge t 3
        ·obtain h39|h39:=lt_or_ge ρ 0
         ·linarith only[bad,f10,f13,f15,f21,f3_1,f4_1,f6,f9,h37,h38,h39]
         ·obtain h40|h40:=lt_or_ge x6 0
          ·linarith only[f35_1,f43,h40]
          ·obtain h41|h41:=lt_or_ge x2 2
           ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f3_1,f9,f97,h37,h39,h41]
           ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f3_1,f43,f6,f9,h37,h38,h41]
        ·obtain h42|h42:=lt_or_ge x1 3
         ·obtain h43|h43:=lt_or_ge x4 2
          ·linarith only[f32_1,h38,h43]
          ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f3_1,f6_1,f9,g2_1,h42,h43]
         ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h42]
      ·linarith only[bad,f10,f13,f16,f19_1,f3_1,f42,f4_1,f6_1,f9,f97,h21]
      ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,f97]
      ·linarith only[f19,f97]
      ·linarith only[f19_1,f97]
    ·obtain h44|h44:=lt_or_ge x1 1
     ·obtain h45|h45:=lt_or_ge x5 0
      ·linarith only[f33_1,f42,h45]
      ·obtain h46|h46:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h47|h47:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h46,h47]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f5,f6_1,f9,h45,h47]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f33,f5,f6,f9,h45,h46]
       ·obtain h48|h48:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f31_1,f42,f4_1,f6_1,f9,g2_1,h44,h48]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f4_1,f6_1,f9,g2_1,h44,h46]
         ·obtain h49|h49:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,h49]
          ·linarith only[bad,f10,f11,f16,f19_1,f3,f31,f4_1,f6_1,f9,h44,h46,h48,h49]
     ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
      ·obtain h50|h50:=lt_or_ge x2 1
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f3_1,f4_1,f9,gdv,h44,h50]
       ·linarith only[f11,f97,h50]
      ·obtain h51|h51:=lt_or_ge x2 2
       ·linarith only[f11_1,f97,h51]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f11,f17,h51]
        ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f42,f4_1,f6_1,f9]
        ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f42,f4_1,f6_1,f9,h51]
      ·obtain h52|h52:=lt_or_ge x3 0
       ·linarith only[f31_1,f42,f97,h52]
       ·obtain h53|h53:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h44,h53]
        ·linarith only[f32,f97,h53]
      ·obtain h54|h54:=lt_or_ge x1 3
       ·obtain h55|h55:=lt_or_ge x4 2
        ·linarith only[f32_1,f97,h55]
        ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h54,h55]
       ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h54]
      ·obtain h56|h56:=lt_or_ge x3 0
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[f19,f20,f26,f31_1,g2,h44,h56]
        ·obtain h57|h57:=lt_or_ge x5 0
         ·linarith only[f33_1,f42,h57]
         ·obtain h58|h58:=lt_or_ge xC 1
          ·linarith only[f16,f20_1,f26,f31_1,g2,h44,h56,h58]
          ·linarith only[bad,f10,f20_1,f26,f31_1,f3_1,f42,f6_1,f9,f97,h44,h56,h58]
       ·obtain h59|h59:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h44,h59]
        ·linarith only[bad,f10,f15,f21,f26,f31,f32,f3_1,f6_1,f9,f97,h44,h56,h59]
      ·obtain h60|h60:=lt_or_ge x1 2
       ·linarith only[f19_1,f97,g2_1,h60]
       ·obtain h61|h61:=lt_or_ge t 3
        ·obtain h62|h62:=lt_or_ge x6 1
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[f13,f19,f20,f21,f33_1,f43,f6,f97,h62]
          ·obtain h63|h63:=lt_or_ge x2 2
           ·linarith only[f11_1,f13,f20_1,f21,f33_1,f43,f6,f97,h62,h63]
           ·linarith only[bad,f10,f11,f13,f16,f19_1,f42,f6,f9,g1,h60,h61,h63]
         ·linarith only[bad,f10,f13,f15,f19_1,f21,f33,f35,f3_1,f6,f9,h60,h61,h62]
        ·obtain h64|h64:=lt_or_ge x1 3
         ·obtain h65|h65:=lt_or_ge x4 2
          ·linarith only[f32_1,h61,h65]
          ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f3_1,f6_1,f9,g2_1,h64,h65]
         ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h64]
      ·linarith only[bad,f10,f13,f16,f19_1,f3_1,f42,f4_1,f6_1,f9,f97,h44]
      ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,f97]
      ·linarith only[f19,f97]
      ·linarith only[f19_1,f97]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h66|h66:=lt_or_ge x6 0
      ·linarith only[f13,f19,f26,f35_1,f42,f43,f6,f7,h66]
      ·obtain h67|h67:=lt_or_ge ρ 0
       ·linarith only[bad,f10,f13,f15,f20_1,f21,f43,f4_1,f9,h67]
       ·linarith only[bad,f10,f13,f15,f20_1,f43,f5,f6_1,f9,g7,h66,h67]
     ·linarith only[f20,f43]
    ·linarith only[f13,f19,f43,f6,f7]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h68|h68:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f15,f20_1,f21,f43,f4_1,f8,f9,h68]
      ·linarith only[bad,f10,f13,f15,f20,f20_1,f5,f7,f9,h68]
     ·linarith only[f20,f26,f43,f7]
    ·linarith only[f19,f26,f43,f7,f8]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f20_1,f43,f6,f7,f8]
     ·linarith only[f13,f19_1,f20,f43,f6,f7]
    ·linarith only[f13,f19,f26,f43,f6,f7,f8]
    ·obtain h69|h69:=lt_or_ge x1 1
     ·obtain h70|h70:=lt_or_ge x6 0
      ·linarith only[f35_1,f43,h70]
      ·obtain h71|h71:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h72|h72:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h71,h72]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f43,f5,f6_1,f9,h72]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f33,f43,f5,f6,f9,h71]
       ·obtain h73|h73:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f31_1,f33,f43,f4_1,f6_1,f9,g2_1,h69,h73]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f3,f4_1,f6_1,f9,h69,h71]
         ·obtain h74|h74:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,h74]
          ·linarith only[bad,f10,f11,f16,f19_1,f31,f4_1,f6_1,f9,g2_1,h69,h71,h73,h74]
     ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
      ·obtain h75|h75:=lt_or_ge x2 1
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f3_1,f4_1,f9,gdv,h69,h75]
       ·linarith only[f11,f97,h75]
      ·obtain h76|h76:=lt_or_ge x2 2
       ·linarith only[f11_1,f97,h76]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f11,f17,h76]
        ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f33,f43,f4_1,f6_1,f9]
        ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f33,f43,f4_1,f6_1,f9,h76]
      ·obtain h77|h77:=lt_or_ge x3 0
       ·linarith only[f31_1,f33,f43,f97,h77]
       ·obtain h78|h78:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h69,h78]
        ·linarith only[f32,f97,h78]
      ·obtain h79|h79:=lt_or_ge x1 3
       ·obtain h80|h80:=lt_or_ge x4 2
        ·linarith only[f32_1,f97,h80]
        ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h79,h80]
       ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h79]
      ·obtain h81|h81:=lt_or_ge x3 0
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[f19,f20,f26,f31_1,g2,h69,h81]
        ·obtain h82|h82:=lt_or_ge x6 0
         ·linarith only[f35_1,f43,h82]
         ·obtain h83|h83:=lt_or_ge xC 1
          ·linarith only[f16,f20_1,f26,f31_1,g2,h69,h81,h83]
          ·linarith only[bad,f10,f20_1,f26,f31_1,f33,f35,f3_1,f6_1,f9,f97,h69,h81,h82,h83]
       ·obtain h84|h84:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h69,h84]
        ·linarith only[bad,f10,f15,f21,f26,f31,f32,f3_1,f6_1,f9,f97,h69,h81,h84]
      ·obtain h85|h85:=lt_or_ge x1 2
       ·linarith only[f19_1,f97,g2_1,h85]
       ·obtain h86|h86:=lt_or_ge t 3
        ·obtain h87|h87:=lt_or_ge ρ 0
         ·linarith only[bad,f10,f13,f15,f21,f3_1,f4_1,f6,f9,h85,h86,h87]
         ·obtain h88|h88:=lt_or_ge x2 2
          ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f3_1,f9,f97,h85,h87,h88]
          ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f3_1,f43,f6,f9,h85,h86,h88]
        ·obtain h89|h89:=lt_or_ge x1 3
         ·obtain h90|h90:=lt_or_ge x4 2
          ·linarith only[f32_1,h86,h90]
          ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f3_1,f6_1,f9,g2_1,h89,h90]
         ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h89]
      ·linarith only[bad,f10,f13,f16,f19_1,f33,f3_1,f43,f4_1,f6_1,f9,f97,h69]
      ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,f97]
      ·linarith only[f19,f97]
      ·linarith only[f19_1,f97]
    ·obtain h91|h91:=lt_or_ge t 1
     ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·obtain h92|h92:=lt_or_ge ρ 0
       ·linarith only[f19,f21,f6,f8,h91,h92]
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f4,f5,f9,h92]
      ·obtain h93|h93:=lt_or_ge ρ 1
       ·linarith only[f13,f20,f20_1,f26,f6,h91,h93]
       ·obtain f17|f17|f17:=f17
        ·obtain h94|h94:=lt_or_ge x2 2
         ·obtain h95|h95:=lt_or_ge x6 0
          ·linarith only[f11_1,f13,f20_1,f42,f43,f6,f7,h93,h94,h95]
          ·linarith only[bad,f10,f13,f15,f19_1,f5,f6,f9,g7,h91,h93,h95]
         ·linarith only[f11,f17,h94]
        ·obtain h96|h96:=lt_or_ge x2 3
         ·linarith only[f11_1,f17,h96]
         ·obtain h97|h97:=lt_or_ge x3 (-4)
          ·obtain h98|h98:=lt_or_ge x6 (-2)
           ·obtain f18|f18|f18:=f18
            ·linarith only[f13,f18,f20_1,f26,f42,f43,f6,f7,h98]
            ·obtain h99|h99:=lt_or_ge x2 5
             ·linarith only[f11_1,f18,h99]
             ·obtain h100|h100:=lt_or_ge ρ 4
              ·linarith only[f11,f20_1,f21,f6,h100,h91,h99]
              ·obtain h101|h101:=lt_or_ge x2 6
               ·linarith only[bad,f10,f13,f16,f19_1,f5,f7,f9,gdv,h100,h101]
               ·linarith only[bad,f10,f11,f13,f16,f20_1,f26,f5,f6,f9,h101,h91]
            ·linarith only[bad,f10,f13,f18,f20_1,f26,f42,f43,f5,f6,f9,h91,h98]
           ·linarith only[f31_1,g7,h91,h97,h98]
          ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f5,f6,f9,h91,h96,h97]
        ·linarith only[bad,f10,f13,f17,f20_1,f26,f5,f6,f9,h91,h93]
     ·obtain h102|h102:=lt_or_ge x1 1
      ·obtain h103|h103:=lt_or_ge x4 1
       ·linarith only[f32_1,h103,h91]
       ·linarith only[bad,f10,f15,f16,f19_1,f26,f3,f32,f4_1,f6_1,f9,h102,h103]
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·obtain h104|h104:=lt_or_ge x2 1
        ·linarith only[bad,f10,f13,f15,f19_1,f21,f3_1,f4_1,f9,gdv,h102,h104]
        ·linarith only[f11,f97,h104]
       ·obtain h105|h105:=lt_or_ge x2 2
        ·linarith only[f11_1,f97,h105]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f11,f17,h105]
         ·obtain h106|h106:=lt_or_ge x2 3
          ·linarith only[f11_1,f17,h106]
          ·obtain h107|h107:=lt_or_ge t 2
           ·obtain h108|h108:=lt_or_ge x4 1
            ·linarith only[f32_1,h108,h91]
            ·linarith only[f32,h107,h108]
           ·obtain h109|h109:=lt_or_ge x1 2
            ·obtain h110|h110:=lt_or_ge x3 (-3)
             ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f3_1,f6_1,f9,g2_1,h102,h107,h110]
             ·linarith only[bad,f10,f11,f16,f19_1,f31,f3_1,f6_1,f9,g2_1,h106,h107,h109,h110]
            ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f3_1,f4_1,f9,h106,h109]
         ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f3_1,f4_1,f9,h102,h105]
       ·obtain h111|h111:=lt_or_ge x3 0
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,f26,f31_1,g2,h102,h111]
         ·obtain h112|h112:=lt_or_ge x4 1
          ·linarith only[f32_1,h112,h91]
          ·linarith only[f32,f97,h112]
        ·obtain h113|h113:=lt_or_ge x4 1
         ·linarith only[f32_1,h113,h91]
         ·linarith only[f32,f97,h113]
       ·obtain h114|h114:=lt_or_ge x1 3
        ·obtain h115|h115:=lt_or_ge x4 2
         ·linarith only[f32_1,f97,h115]
         ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h114,h115]
        ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h114]
       ·obtain h116|h116:=lt_or_ge x3 0
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,f26,f31_1,g2,h102,h116]
         ·obtain h117|h117:=lt_or_ge x4 1
          ·linarith only[f32_1,h117,h91]
          ·obtain h118|h118:=lt_or_ge xC 1
           ·linarith only[f16,f20_1,f26,f31_1,g2,h102,h116,h118]
           ·obtain h119|h119:=lt_or_ge x2 2
            ·linarith only[f11_1,f20_1,f26,f31_1,g2,h102,h116,h119]
            ·linarith only[bad,f10,f11,f16,f20_1,f26,f32,f3_1,f6_1,f9,f97,h102,h117,h119]
        ·obtain h120|h120:=lt_or_ge x4 1
         ·linarith only[f32_1,h120,h91]
         ·linarith only[bad,f10,f15,f21,f26,f31,f32,f3_1,f6_1,f9,f97,h102,h116,h120]
       ·obtain h121|h121:=lt_or_ge x1 2
        ·linarith only[f19_1,f97,g2_1,h121]
        ·obtain h122|h122:=lt_or_ge t 3
         ·obtain h123|h123:=lt_or_ge ρ 0
          ·linarith only[bad,f10,f13,f15,f21,f3_1,f4_1,f6,f9,h121,h122,h123]
          ·obtain h124|h124:=lt_or_ge x2 2
           ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f3_1,f9,f97,h121,h123,h124]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,h124]
            ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f3_1,f6,f9,h121,h122]
            ·linarith only[bad,f10,f11,f13,f17,f21,f3_1,f4,f6,f9,h121,h122,h124]
         ·obtain h125|h125:=lt_or_ge x1 3
          ·obtain h126|h126:=lt_or_ge x4 2
           ·linarith only[f32_1,h122,h126]
           ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f3_1,f6_1,f9,g2_1,h125,h126]
          ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h125]
       ·obtain f17|f17|f17:=f17
        ·linarith only[bad,f10,f13,f16,f17,f19_1,f3_1,f4,f9,f97,h102]
        ·obtain h127|h127:=lt_or_ge x2 3
         ·linarith only[f11_1,f17,h127]
         ·obtain h128|h128:=lt_or_ge t 2
          ·obtain h129|h129:=lt_or_ge x4 1
           ·linarith only[f32_1,h129,h91]
           ·linarith only[f32,h128,h129]
          ·obtain h130|h130:=lt_or_ge x1 2
           ·obtain h131|h131:=lt_or_ge x3 (-3)
            ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f3_1,f6_1,f9,g2_1,h102,h128,h131]
            ·linarith only[bad,f10,f11,f16,f19_1,f31,f3_1,f6_1,f9,g2_1,h127,h128,h130,h131]
           ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f3_1,f9,f97,h127,h130]
        ·linarith only[bad,f10,f13,f17,f19_1,f21,f3_1,f4,f9,f97,h102]
       ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f4_1,f9,f97]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain f22|f22:=f22
    ·linarith only[f20,f22]
    ·obtain h132|h132:=lt_or_ge x1 2
     ·obtain h133|h133:=lt_or_ge x4 1
      ·obtain h134|h134:=lt_or_ge x5 0
       ·linarith only[f13,f19,f20,f26,f33_1,f6,f7,h134]
       ·obtain h135|h135:=lt_or_ge x6 0
        ·linarith only[f35_1,h134,h135]
        ·obtain h136|h136:=lt_or_ge ρ 0
         ·linarith only[f13,f19,f26,f32_1,f6,f8,h133,h136]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f5,f6_1,f9,h134,h136]
      ·linarith only[bad,f10,f15,f20_1,f21,f3,f32,f4_1,f6_1,f8,f9,h132,h133]
     ·obtain h137|h137:=lt_or_ge x6 1
      ·linarith only[f13,f19,f20,f26,f6,g2,g7_1,h132,h137]
      ·obtain h138|h138:=lt_or_ge x3 2
       ·linarith only[f19,f20,f26,f31_1,g2,h132,h138]
       ·obtain h139|h139:=lt_or_ge x4 2
        ·linarith only[bad,f10,f13,f15,f20_1,f31,f32_1,f4_1,f6,f8,f9,h138,h139]
        ·obtain h140|h140:=lt_or_ge x6 2
         ·linarith only[f31,f32,g7_1,h138,h139,h140]
         ·obtain h141|h141:=lt_or_ge x3 3
          ·linarith only[bad,f10,f15,f19,f20,f21,f31_1,f4_1,f6_1,f9,g7,h140,h141]
          ·obtain h142|h142:=lt_or_ge x1 5
           ·linarith only[bad,f10,f13,f15,f20_1,f3,f31,f4_1,f8,f9,h141,h142]
           ·obtain h143|h143:=lt_or_ge x4 3
            ·linarith only[f13,f19,f32_1,f6,g2,h142,h143]
            ·obtain h144|h144:=lt_or_ge x5 7
             ·linarith only[bad,f10,f15,f19,f20,f21,f32,f33_1,f4_1,f6_1,f9,h143,h144]
             ·obtain h145|h145:=lt_or_ge ρ (-5)
              ·obtain h146|h146:=lt_or_ge x6 4
               ·linarith only[f13,f19,f20,f22,f6,g7_1,h145,h146]
               ·obtain h147|h147:=lt_or_ge a 16
                ·linarith only[f22,f8,h145,h147]
                ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f4_1,f9,h147]
              ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f4_1,f6_1,f9,h144,h145]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·linarith only[f20,f43]
    ·linarith only[f13,f20_1,f43,f6,f7]
    ·linarith only[f13,f20,f21,f43,f7]
    ·linarith only[f13,f20,f20_1,f21,f43,f7]
    ·linarith only[f13,f19_1,f20,f43,f6,f7]
    ·linarith only[f13,f20,f20_1,f21,f43,f6,f7]
    ·obtain h148|h148:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h148]
     ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f33,f43,f4_1,f6_1,f9,h148]
    ·obtain h149|h149:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h149]
     ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f5,f9,h149]
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain h150|h150:=lt_or_ge x5 1
    ·obtain h151|h151:=lt_or_ge x6 0
     ·linarith only[f13,f19,f20,f26,f6,f7,g7_1,h151]
     ·obtain h152|h152:=lt_or_ge x1 1
      ·obtain h153|h153:=lt_or_ge ρ 0
       ·linarith only[f26,f8,g2_1,h152,h153]
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f35,f5,f6_1,f9,h151,h153]
      ·linarith only[f13,f19,f20,f26,f33_1,f6,g2,h150,h152]
    ·obtain h154|h154:=lt_or_ge x4 1
     ·linarith only[bad,f10,f13,f15,f20_1,f32_1,f33,f5,f6,f8,f9,h150,h154]
     ·obtain h155|h155:=lt_or_ge x3 2
      ·linarith only[bad,f10,f15,f20_1,f21,f31_1,f32,f4_1,f6_1,f8,f9,h154,h155]
      ·linarith only[bad,f10,f13,f15,f20_1,f21,f31,f4_1,f8,f9,h155]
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
   ·obtain h156|h156:=lt_or_ge x4 1
    ·linarith only[f19,f26,f32_1,f6,f7,h156]
    ·linarith only[bad,f10,f14,f15,f16,f19_1,f26,f32,f5,f6_1,f9,h156]
theorem bpSdeep0k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  255069*((8*a+20*ρ-8*τ))+2040362*(H)-80914*(a)-112325*(y)-1959429*(τ)+2449287*(ucQ76 2 τ)+107903*(i)+426875*(m)-1038170*((a%2))+3110141:=by
 have hL:=bpLdeep0k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep1 s dv info lev)
 linarith only[hL]
theorem bpLdeep0k2 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) (hh:bpHdeep2 H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ) :
 0 ≤ 2040362*H+1959638*a+107903*i+426875*m-1038170*x0-728414*xA+2449287*xC-112325*y+5101380*ρ-3999981*τ:=by
 obtain ⟨_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,_,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f36,f36_1⟩,f97,_,⟨f110,f110_1⟩,⟨f111,_⟩,f112,_,⟨_,f114_1⟩,_,_,_,_,_,_,_,⟨_,g2_1⟩,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2040362*H-1959638*a-107903*i-426875*m+1038170*x0+728414*xA-2449287*xC+112325*y-5101380*ρ+3999981*τ-1 := by clear * - bad0;omega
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
        ·obtain h7|h7:=lt_or_ge ρ (-1)
         ·linarith only[f112,f13,f19,f22,f6,h6,h7]
         ·linarith only[bad,f10,f13,f15,f20_1,f21,f27,f3_1,f4,f9,h5,h7]
        ·obtain h8|h8:=lt_or_ge x1 3
         ·linarith only[bad,f10,f15,f20_1,f21,f22,f27,f3_1,f6_1,f9,g2_1,h6,h8]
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
   ·linarith only[bad,f10,f114_1,f13,f15,f20,f20_1,f21,f27,f5,f6,f9,h13]
   ·linarith only[f13,f20_1,f36_1,f6,f7,h13]
  ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
   ·linarith only[bad,f10,f13,f15,f19_1,f21,f27,f36,f4_1,f6_1,f9,f97,h13]
   ·obtain h14|h14:=lt_or_ge x3 2
    ·linarith only[f110_1,f97,h14]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f110,f17,h14]
     ·obtain h15|h15:=lt_or_ge x3 3
      ·linarith only[f110_1,f17,h15]
      ·linarith only[bad,f10,f110,f13,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h13,h15]
     ·linarith only[bad,f10,f110,f13,f17,f19_1,f21,f27,f36,f4_1,f6_1,f9,h13,h14]
   ·linarith only[f36,f97,h13]
   ·obtain h16|h16:=lt_or_ge x2 2
    ·linarith only[f36_1,f97,h16]
    ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h16]
   ·obtain h17|h17:=lt_or_ge x1 1
    ·obtain h18|h18:=lt_or_ge ρ 1
     ·linarith only[bad,f10,f15,f19_1,f21,f27,f3,f36,f4_1,f6_1,f9,h13,h17,h18]
     ·obtain f17|f17|f17:=f17
      ·obtain h19|h19:=lt_or_ge x3 2
       ·linarith only[bad,f10,f110_1,f15,f19_1,f27,f36,f4_1,f6_1,f9,g2_1,h13,h17,h18,h19]
       ·linarith only[f110,f17,h19]
      ·obtain h20|h20:=lt_or_ge x3 3
       ·linarith only[f110_1,f17,h20]
       ·linarith only[bad,f10,f110,f16,f19_1,f21,f27,f3,f36,f4_1,f6_1,f9,h13,h17,h20]
      ·linarith only[bad,f10,f17,f19_1,f21,f27,f3,f36,f4_1,f6_1,f9,h13,h17,h18]
    ·obtain h21|h21:=lt_or_ge ρ 1
     ·linarith only[bad,f10,f15,f21,f27,f36,f3_1,f4_1,f6_1,f9,f97,h13,h17,h21]
     ·obtain f17|f17|f17:=f17
      ·linarith only[bad,f10,f16,f17,f19_1,f27,f36,f3_1,f6_1,f9,f97,h13,h17,h21]
      ·linarith only[bad,f10,f16,f17,f19_1,f21,f27,f36,f3_1,f6_1,f9,f97,h13,h17]
      ·linarith only[bad,f10,f17,f19_1,f21,f27,f36,f3_1,f6_1,f9,f97,h13,h17,h21]
   ·obtain h22|h22:=lt_or_ge x1 2
    ·linarith only[f19_1,f97,g2_1,h22]
    ·obtain h23|h23:=lt_or_ge x2 2
     ·linarith only[f13,f36_1,f6,f97,h23]
     ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h23]
   ·obtain f17|f17|f17:=f17
    ·obtain h24|h24:=lt_or_ge x3 2
     ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f27,f36,f4_1,f6_1,f9,f97,h13,h24]
     ·linarith only[f110,f17,h24]
    ·obtain h25|h25:=lt_or_ge x3 3
     ·linarith only[f110_1,f17,h25]
     ·linarith only[bad,f10,f110,f13,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h13,h25]
    ·linarith only[bad,f10,f13,f17,f19_1,f21,f27,f36,f4_1,f6_1,f9,f97,h13]
   ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f27,f4_1,f9,f97]
   ·linarith only[f19,f97]
   ·linarith only[f19_1,f97]
 ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f22|f22:=f22
   ·linarith only[f20,f22]
   ·obtain h26|h26:=lt_or_ge t 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,h26]
    ·obtain h27|h27:=lt_or_ge x1 1
     ·linarith only[bad,f10,f112,f15,f20_1,f21,f27,f3,f4_1,f6_1,f9,h26,h27]
     ·obtain h28|h28:=lt_or_ge t 2
      ·obtain h29|h29:=lt_or_ge x2 1
       ·linarith only[f36_1,h26,h29]
       ·linarith only[f36,h28,h29]
      ·obtain h30|h30:=lt_or_ge x1 2
       ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3_1,f6_1,f9,g2_1,h28,h30]
       ·obtain h31|h31:=lt_or_ge t 3
        ·obtain h32|h32:=lt_or_ge ρ (-1)
         ·linarith only[f112,f13,f19,f22,f6,h31,h32]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f27,f3_1,f4,f9,h30,h32]
        ·obtain h33|h33:=lt_or_ge x1 3
         ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3_1,f6_1,f9,g2_1,h31,h33]
         ·obtain h34|h34:=lt_or_ge t 4
          ·linarith only[bad,f10,f111,f13,f15,f19,f20,f22,f27,f3_1,f9,h33,h34]
          ·obtain h35|h35:=lt_or_ge x1 4
           ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3_1,f6_1,f9,g2_1,h34,h35]
           ·obtain h36|h36:=lt_or_ge t 5
            ·linarith only[bad,f10,f111,f13,f15,f19,f20,f22,f27,f3_1,f9,h35,h36]
            ·obtain h37|h37:=lt_or_ge x1 5
             ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3_1,f6_1,f9,g2_1,h36,h37]
             ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f27,f3_1,f4_1,f9,h37]
  ·obtain h38|h38:=lt_or_ge x2 1
   ·linarith only[f13,f20_1,f36_1,f6,f7,h38]
   ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f27,f36,f4_1,f6_1,f9,h38]
 ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f22|f22:=f22
   ·linarith only[f20,f22]
   ·obtain h39|h39:=lt_or_ge t 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,h39]
    ·obtain h40|h40:=lt_or_ge x1 1
     ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3,f4_1,f6_1,f9,h39,h40]
     ·obtain h41|h41:=lt_or_ge t 2
      ·obtain h42|h42:=lt_or_ge x2 1
       ·linarith only[f36_1,h39,h42]
       ·linarith only[f36,h41,h42]
      ·obtain h43|h43:=lt_or_ge x1 2
       ·linarith only[bad,f10,f112,f15,f20_1,f21,f27,f3_1,f6_1,f9,g2_1,h41,h43]
       ·linarith only[bad,f10,f112,f13,f15,f20_1,f21,f27,f3_1,f4_1,f9,h43]
  ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f27,f4_1,f5,f9]
theorem bpSdeep0k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  255069*((8*a+20*ρ-8*τ))+2040362*(H)-80914*(a)-112325*(y)-1959429*(τ)+2449287*(ucQ76 2 τ)+107903*(i)+426875*(m)-1038170*((a%2))-728414*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bpLdeep0k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep2 s dv info lev)
 linarith only[hL]
theorem bpLdeep0k3 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHdeep3 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0 ≤ 2040362*H+1959638*a+107903*i+426875*m-1038170*x0+2449287*xC-112325*y+5101380*ρ-3999981*τ-7092643:=by
 obtain ⟨_,_,_,⟨f6,f6_1⟩,_,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,⟨f22,f22_1⟩,⟨f25,f25_1⟩,_,_,_,_,_,⟨f113,f113_1⟩,_,_,_,_,_,⟨gC,gC_1⟩,⟨g1,_⟩,_,_,_,_,⟨_,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2040362*H-1959638*a-107903*i-426875*m+1038170*x0-2449287*xC+112325*y-5101380*ρ+3999981*τ+7092642 := by clear * - bad0;omega
 obtain h1|h1:=lt_or_ge x2 1
 ·linarith only[f13,f19,f22,f25_1,f6,h1]
 ·obtain h2|h2:=lt_or_ge x3 0
  ·obtain h3|h3:=lt_or_ge ρ 2
   ·linarith only[f113_1,f14,f19,f22_1,h2,h3]
   ·obtain h4|h4:=lt_or_ge x4 1
    ·linarith only[f113_1,f16,f19,f22,gC,h2,h3,h4]
    ·obtain h5|h5:=lt_or_ge x3 (-3)
     ·obtain h6|h6:=lt_or_ge xC 5
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[f113_1,f19,f20,f22,h3,h5]
       ·linarith only[f113_1,f14,f16,f20_1,f22,h5,h6]
      ·obtain h7|h7:=lt_or_ge x1 4
       ·linarith only[bad,f10,f113_1,f11_1,f14,f22_1,f25,f6_1,f9,g1,g6_1,h1,h5,h6,h7]
       ·obtain h8|h8:=lt_or_ge x4 2
        ·linarith only[f11,f16,gC,h7,h8]
        ·obtain h9|h9:=lt_or_ge ρ 5
         ·linarith only[bad,f10,f14,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,gC_1,h1,h8,h9]
         ·linarith only[bad,f10,f14,f16,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,h1,h9]
     ·obtain h10|h10:=lt_or_ge ρ 3
      ·linarith only[bad,f10,f14,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,gC_1,h1,h10,h4]
      ·linarith only[bad,f10,f113,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,gC_1,h1,h10,h4,h5]
  ·obtain h11|h11:=lt_or_ge τ 2
   ·obtain h12|h12:=lt_or_ge x1 1
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[bad,f10,f14,f15,f20,f20_1,f22_1,f25,f6_1,f9,g1,g6_1,h1]
     ·linarith only[f11_1,f20,h12]
    ·linarith only[f11,h11,h12]
   ·linarith only[bad,f10,f113,f16,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,h1,h11,h2]
theorem bpSdeep0k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  255069*((8*a+20*ρ-8*τ))+2040362*(H)-80914*(a)-112325*(y)-1959429*(τ)+2449287*(ucQ76 2 τ)+107903*(i)+426875*(m)-1038170*((a%2))-7092643:=by
 have hL:=bpLdeep0k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep3 s dv info lev)
 linarith only[hL]
theorem bpLdeep0k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 2040362*H+1959638*a+107903*i+426875*m-1038170*x0+2449287*xC-112325*y+5101380*ρ-3999981*τ:=by
 obtain ⟨_,_,_,⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,_,f24,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f37,f37_1⟩,_,_,_,f44,f45,f97,_,_,⟨f111,_⟩,_,⟨_,f113_1⟩,⟨_,f114_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,_⟩,_,⟨g2,g2_1⟩,_,_,_,_,_,⟨g8,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2040362*H-1959638*a-107903*i-426875*m+1038170*x0-2449287*xC+112325*y-5101380*ρ+3999981*τ-1 := by clear * - bad0;omega
 obtain f31|f31|f31:=f31
 ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
  ·obtain h1|h1:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f19,f44,f5,f6,f9,h1]
   ·linarith only[bad,f10,f13,f15,f31,f44,f4_1,f5,f6_1,f9,h1]
  ·linarith only[f13,f19,f44,f6,f7]
  ·obtain h2|h2:=lt_or_ge x6 0
   ·linarith only[f13,f14,f19,f35_1,f44,f6,f7,h2]
   ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
    ·obtain h3|h3:=lt_or_ge t 1
     ·linarith only[bad,f10,f13,f14,f15,f19,f24,f5,f6,f9,h3]
     ·linarith only[bad,f10,f13,f15,f19_1,f24,f31,f4_1,f6_1,f9,h3]
    ·obtain h4|h4:=lt_or_ge x7 0
     ·linarith only[f37_1,h2,h4]
     ·obtain h5|h5:=lt_or_ge x0 1
      ·obtain f20|f20:=f20
       ·linarith only[bad,f10,f13,f15,f20,f24,f31,f7,f9,h5]
       ·obtain h6|h6:=lt_or_ge a 1
        ·linarith only[bad,f10,f13,f15,f20,f24,f35,f6_1,f9,h2,h5,h6]
        ·linarith only[bad,f10,f13,f15,f19,f31,f44,f9,h5,h6]
      ·obtain h7|h7:=lt_or_ge t 1
       ·linarith only[f13,f19,f5,f6,h5,h7]
       ·linarith only[bad,f10,f15,f24,f31,f44,f4_1,f5,f6_1,f9,h7]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f13,f15,f19,f20,f24,f31,f7,f9]
     ·obtain h8|h8:=lt_or_ge x7 0
      ·linarith only[f37_1,h2,h8]
      ·obtain h9|h9:=lt_or_ge a 1
       ·linarith only[bad,f10,f13,f15,f20,f24,f31,f35,f6_1,f9,h2,h9]
       ·linarith only[bad,f10,f13,f15,f19,f24,f31,f44,f9,h9]
    ·linarith only[f14,f24,f44,f8]
  ·linarith only[f14,f19,f44,f7,f8]
  ·linarith only[f13,f19_1,f44,f6,f7,f8]
  ·linarith only[f13,f14,f19,f44,f6,f7,f8]
  ·obtain f20|f20:=f20
   ·obtain h10|h10:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f14,f15,f19,f20,f5,f6,f9,h10]
    ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f5,f6_1,f9,h10]
   ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
    ·obtain h11|h11:=lt_or_ge t 1
     ·linarith only[bad,f10,f13,f15,f19,f31,f45,f5,f6,f9,h11]
     ·linarith only[bad,f10,f13,f15,f20,f31,f45,f4_1,f6_1,f9,h11]
    ·linarith only[f13,f19,f45,f6,f7]
    ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
     ·obtain h12|h12:=lt_or_ge t 1
      ·linarith only[bad,f10,f13,f15,f19,f24,f31,f5,f6,f9,h12]
      ·linarith only[bad,f10,f15,f20,f24,f31,f45,f4_1,f6_1,f9,h12]
     ·obtain h13|h13:=lt_or_ge x6 0
      ·linarith only[f35_1,f44,h13]
      ·obtain h14|h14:=lt_or_ge x7 0
       ·linarith only[f37_1,h13,h14]
       ·obtain h15|h15:=lt_or_ge x0 1
        ·obtain h16|h16:=lt_or_ge a 1
         ·linarith only[bad,f10,f13,f15,f20,f24,f44,f6_1,f9,h15,h16]
         ·linarith only[bad,f10,f13,f15,f19,f31,f45,f9,h15,h16]
        ·obtain h17|h17:=lt_or_ge t 1
         ·linarith only[f13,f19,f5,f6,h15,h17]
         ·linarith only[bad,f10,f15,f20,f24,f31,f45,f4_1,f6_1,f9,h17]
     ·obtain h18|h18:=lt_or_ge x6 0
      ·linarith only[f35_1,f44,h18]
      ·obtain h19|h19:=lt_or_ge x7 0
       ·linarith only[f37_1,h18,h19]
       ·obtain h20|h20:=lt_or_ge a 1
        ·linarith only[bad,f10,f13,f14,f15,f20,f24,f44,f6_1,f9,h20]
        ·linarith only[bad,f10,f13,f15,f19,f24,f31,f45,f9,h20]
     ·linarith only[f14,f24,f45,f8]
    ·linarith only[f14,f19,f45,f7,f8]
    ·linarith only[f13,f20,f45,f6,f7,f8]
    ·linarith only[f13,f14,f44,f45,f6,f7,f8]
    ·obtain h21|h21:=lt_or_ge x7 0
     ·linarith only[f37_1,f45,h21]
     ·obtain h22|h22:=lt_or_ge a 3
      ·obtain h23|h23:=lt_or_ge x1 1
       ·obtain h24|h24:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f15,f20,f44,f5,f6,f9,g9,gC,h24]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f14,f15,f20,f24,f4_1,f6_1,f9,g2_1,h23,h24]
         ·obtain h25|h25:=lt_or_ge x4 0
          ·linarith only[bad,f10,f15,f20,f24,f3,f33_1,f44,f4_1,f6_1,f9,h23,h25]
          ·linarith only[bad,f10,f15,f20,f24,f33,f4_1,f6_1,f9,g2_1,h23,h24,h25]
         ·linarith only[bad,f10,f14,f15,f20,f24,f3,f35,f45,f6_1,f9,h23,h24]
         ·linarith only[f14,f24,f8,h22]
       ·obtain h26|h26:=lt_or_ge x4 0
        ·linarith only[bad,f10,f16,f19,f31,f33_1,f35,f3_1,f45,f6_1,f9,h22,h23,h26]
        ·obtain h27|h27:=lt_or_ge x2 1
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f9,gdv,h22,h23,h27]
         ·linarith only[bad,f10,f11,f13,f16,f20,f33,f3_1,f9,h22,h23,h26,h27]
      ·obtain h28|h28:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,h22,h28]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f9,f97,h28]
        ·obtain h29|h29:=lt_or_ge x1 2
         ·linarith only[bad,f10,f14,f16,f20,f3,f44,f4_1,f6_1,f9,f97,h29]
         ·linarith only[bad,f10,f13,f16,f19,f31,f3_1,f4_1,f9,f97,h29]
        ·linarith only[f97,h28]
        ·linarith only[bad,f10,f13,f15,f16,f20,f31,f4_1,f6_1,f9,f97]
        ·obtain h30|h30:=lt_or_ge x4 0
         ·obtain h31|h31:=lt_or_ge xC 1
          ·linarith only[f14,f16,f19,f33_1,h22,h30,h31]
          ·linarith only[bad,f10,f20,f31,f35,f3_1,f45,f6_1,f9,f97,g2_1,h28,h31]
         ·linarith only[bad,f10,f15,f20,f31,f33,f3_1,f6_1,f9,f97,g2_1,h28,h30]
        ·obtain h32|h32:=lt_or_ge t 3
         ·linarith only[f13,f6,f97,h32]
         ·linarith only[bad,f10,f13,f15,f16,f20,f31,f4_1,f6_1,f9,h32]
        ·linarith only[bad,f10,f13,f16,f20,f35,f45,f4_1,f6_1,f9,f97,h28]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4_1,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f20,f97]
    ·obtain h33|h33:=lt_or_ge x6 0
     ·linarith only[f35_1,f44,h33]
     ·obtain h34|h34:=lt_or_ge a 3
      ·obtain h35|h35:=lt_or_ge x1 1
       ·obtain h36|h36:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f15,f20,f44,f5,f6,f9,g9,gC,h36]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f15,f20,f24,f3,f31,f4_1,f6_1,f9,h35,h36]
         ·obtain h37|h37:=lt_or_ge x4 0
          ·linarith only[bad,f10,f15,f20,f24,f33_1,f35,f4_1,f6_1,f9,g2_1,h33,h35,h37]
          ·linarith only[bad,f10,f15,f20,f24,f33,f4_1,f6_1,f9,g2_1,h35,h36,h37]
         ·linarith only[bad,f10,f14,f15,f20,f24,f3,f44,f6_1,f9,h35,h36]
         ·linarith only[f14,f24,f8,h34]
       ·obtain h38|h38:=lt_or_ge x4 0
        ·linarith only[bad,f10,f16,f19,f31,f33_1,f3_1,f44,f6_1,f9,h34,h35,h38]
        ·obtain h39|h39:=lt_or_ge x2 1
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f9,gdv,h34,h35,h39]
         ·linarith only[bad,f10,f11,f13,f16,f20,f33,f3_1,f9,h34,h35,h38,h39]
      ·obtain h40|h40:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,h34,h40]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f9,f97,h40]
        ·obtain h41|h41:=lt_or_ge x1 2
         ·linarith only[bad,f10,f14,f16,f20,f3,f35,f4_1,f6_1,f9,f97,h33,h41]
         ·linarith only[bad,f10,f13,f16,f19,f31,f3_1,f4_1,f9,f97,h41]
        ·linarith only[f97,h40]
        ·linarith only[bad,f10,f13,f15,f16,f20,f31,f4_1,f6_1,f9,f97]
        ·obtain h42|h42:=lt_or_ge x4 0
         ·obtain h43|h43:=lt_or_ge xC 1
          ·linarith only[f14,f16,f19,f33_1,h34,h42,h43]
          ·linarith only[bad,f10,f20,f31,f3_1,f44,f6_1,f9,f97,g2_1,h40,h43]
         ·linarith only[bad,f10,f15,f20,f31,f33,f3_1,f6_1,f9,f97,g2_1,h40,h42]
        ·obtain h44|h44:=lt_or_ge t 3
         ·linarith only[f13,f6,f97,h44]
         ·linarith only[bad,f10,f13,f15,f16,f20,f31,f4_1,f6_1,f9,h44]
        ·linarith only[bad,f10,f13,f16,f20,f44,f4_1,f6_1,f9,f97,h40]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4_1,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f20,f97]
  ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
   ·obtain h45|h45:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f14,f15,f19,f45,f5,f6,f9,h45]
    ·linarith only[bad,f10,f13,f15,f31,f45,f4_1,f5,f6_1,f9,h45]
   ·linarith only[f13,f19,f45,f6,f7]
   ·obtain h46|h46:=lt_or_ge x7 0
    ·linarith only[f13,f14,f19,f37_1,f44,f45,f6,f7,h46]
    ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
     ·obtain h47|h47:=lt_or_ge t 1
      ·linarith only[bad,f10,f13,f14,f15,f19,f24,f5,f6,f9,h47]
      ·linarith only[bad,f10,f13,f15,f19_1,f24,f31,f4_1,f6_1,f9,h47]
     ·obtain h48|h48:=lt_or_ge x0 1
      ·obtain f20|f20:=f20
       ·linarith only[bad,f10,f13,f15,f20,f24,f31,f7,f9,h48]
       ·obtain h49|h49:=lt_or_ge a 1
        ·linarith only[bad,f10,f13,f15,f20,f24,f35,f37,f6_1,f9,h46,h48,h49]
        ·linarith only[bad,f10,f13,f15,f19,f31,f45,f9,h48,h49]
      ·obtain h50|h50:=lt_or_ge t 1
       ·linarith only[f13,f19,f5,f6,h48,h50]
       ·linarith only[bad,f10,f15,f24,f31,f45,f4_1,f5,f6_1,f9,h50]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f10,f13,f15,f19,f20,f24,f31,f7,f9]
      ·obtain h51|h51:=lt_or_ge a 1
       ·linarith only[bad,f10,f13,f15,f20,f24,f31,f35,f37,f6_1,f9,h46,h51]
       ·linarith only[bad,f10,f13,f15,f19,f24,f31,f45,f9,h51]
     ·linarith only[f14,f24,f45,f8]
   ·linarith only[f14,f19,f45,f7,f8]
   ·linarith only[f13,f19_1,f45,f6,f7,f8]
   ·linarith only[f13,f14,f19,f45,f6,f7,f8]
   ·obtain f20|f20:=f20
    ·obtain h52|h52:=lt_or_ge t 1
     ·linarith only[bad,f10,f13,f14,f15,f19,f20,f5,f6,f9,h52]
     ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f5,f6_1,f9,h52]
    ·obtain h53|h53:=lt_or_ge x7 0
     ·linarith only[f37_1,f45,h53]
     ·obtain h54|h54:=lt_or_ge a 3
      ·obtain h55|h55:=lt_or_ge x1 1
       ·obtain h56|h56:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f14,f15,f19,f35,f37,f5,f6,f9,h53,h56]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f14,f15,f20,f24,f4_1,f6_1,f9,g2_1,h55,h56]
         ·obtain h57|h57:=lt_or_ge x4 0
          ·linarith only[bad,f10,f15,f20,f24,f33_1,f35,f45,f4_1,f6_1,f9,g2_1,h55,h57]
          ·linarith only[bad,f10,f15,f20,f24,f33,f4_1,f6_1,f9,g2_1,h55,h56,h57]
         ·linarith only[bad,f10,f14,f15,f20,f24,f3,f35,f45,f6_1,f9,h55,h56]
         ·linarith only[f14,f24,f8,h54]
       ·obtain h58|h58:=lt_or_ge x4 0
        ·linarith only[bad,f10,f16,f19,f31,f33_1,f35,f37,f3_1,f6_1,f9,h53,h54,h55,h58]
        ·obtain h59|h59:=lt_or_ge x2 1
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f9,gdv,h54,h55,h59]
         ·linarith only[bad,f10,f11,f13,f16,f20,f33,f3_1,f9,h54,h55,h58,h59]
      ·obtain h60|h60:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,h54,h60]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f9,f97,h60]
        ·obtain h61|h61:=lt_or_ge x1 2
         ·linarith only[bad,f10,f14,f16,f20,f3,f35,f45,f4_1,f6_1,f9,f97,h61]
         ·linarith only[bad,f10,f13,f16,f19,f31,f3_1,f4_1,f9,f97,h61]
        ·linarith only[f97,h60]
        ·linarith only[bad,f10,f13,f15,f16,f20,f31,f4_1,f6_1,f9,f97]
        ·obtain h62|h62:=lt_or_ge x4 0
         ·obtain h63|h63:=lt_or_ge xC 1
          ·linarith only[f14,f16,f19,f33_1,h54,h62,h63]
          ·linarith only[bad,f10,f20,f31,f35,f37,f3_1,f6_1,f9,f97,g2_1,h53,h60,h63]
         ·linarith only[bad,f10,f15,f20,f31,f33,f3_1,f6_1,f9,f97,g2_1,h60,h62]
        ·obtain h64|h64:=lt_or_ge t 3
         ·linarith only[f13,f6,f97,h64]
         ·linarith only[bad,f10,f13,f15,f16,f20,f31,f4_1,f6_1,f9,h64]
        ·linarith only[bad,f10,f13,f16,f20,f35,f45,f4_1,f6_1,f9,f97,h60]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4_1,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f20,f97]
   ·obtain h65|h65:=lt_or_ge t 1
    ·obtain h66|h66:=lt_or_ge x3 1
     ·obtain h67|h67:=lt_or_ge x4 (-1)
      ·obtain h68|h68:=lt_or_ge xC 1
       ·linarith only[f14,f16,f19,f33_1,f7,h67,h68]
       ·obtain h69|h69:=lt_or_ge τ 3
        ·linarith only[f14,f19,f33_1,f7,h67,h69]
        ·linarith only[f12_1,f19,f31,f6,h65,h66,h69]
      ·obtain h70|h70:=lt_or_ge x7 0
       ·linarith only[f13,f19,f33,f44,f45,f6,f7,h67,h70]
       ·linarith only[bad,f10,f13,f15,f35,f37,f5,f6,f7,f9,g9,gC,h65,h70]
     ·obtain h71|h71:=lt_or_ge x2 3
      ·obtain f17|f17|f17:=f17
       ·linarith only[bad,f10,f12,f13,f16,f17,f5,f6,f7,f9,h65,h66]
       ·linarith only[f11_1,f17,h71]
       ·linarith only[bad,f10,f11_1,f12,f13,f17,f5,f6,f7,f9,h65,h66,h71]
      ·obtain h72|h72:=lt_or_ge x7 (-2)
       ·obtain f18|f18|f18:=f18
        ·linarith only[f13,f14,f18,f19,f44,f45,f6,f7,h72]
        ·obtain h73|h73:=lt_or_ge x2 5
         ·linarith only[f11_1,f18,h73]
         ·linarith only[bad,f10,f11,f13,f14,f16,f19,f5,f6,f9,h65,h73]
        ·linarith only[bad,f10,f13,f14,f18,f19,f44,f45,f5,f6,f9,h65,h72]
       ·linarith only[bad,f10,f11,f13,f16,f35,f37,f5,f6,f7,f9,h65,h71,h72]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f13,f15,f19_1,f20,f31,f4_1,f6_1,f9,h65]
     ·obtain h74|h74:=lt_or_ge x1 1
      ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
       ·linarith only[bad,f10,f15,f20,f24,f3,f31,f4_1,f6_1,f9,h65,h74]
       ·obtain h75|h75:=lt_or_ge x5 1
        ·linarith only[f34_1,h65,h75]
        ·linarith only[bad,f10,f15,f16,f20,f24,f34,f4_1,f6_1,f9,g2_1,h74,h75]
       ·linarith only[bad,f10,f14,f15,f16,f20,f24,f3,f6_1,f9,h65,h74]
       ·linarith only[f14,f24,f8,g2_1,h74]
      ·obtain h76|h76:=lt_or_ge t 2
       ·obtain h77|h77:=lt_or_ge x5 1
        ·linarith only[f34_1,h65,h77]
        ·linarith only[f34,h76,h77]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f9,f97,h76]
        ·obtain h78|h78:=lt_or_ge x1 2
         ·obtain h79|h79:=lt_or_ge x2 2
          ·linarith only[f11_1,f97,h79]
          ·obtain f17|f17|f17:=f17
           ·linarith only[f11,f17,h79]
           ·linarith only[bad,f10,f16,f17,f20,f31,f3_1,f6_1,f9,g2_1,h76,h78]
           ·linarith only[bad,f10,f11,f17,f20,f31,f3_1,f6_1,f9,g2_1,h76,h78,h79]
         ·linarith only[bad,f10,f13,f16,f19,f31,f3_1,f4_1,f9,f97,h78]
        ·linarith only[f97,h76]
        ·linarith only[bad,f10,f13,f15,f16,f20,f31,f4_1,f6_1,f9,f97]
        ·obtain h80|h80:=lt_or_ge x4 0
         ·obtain h81|h81:=lt_or_ge xC 1
          ·linarith only[bad,f10,f16,f19,f31,f33_1,f3_1,f9,g2,h74,h80,h81]
          ·obtain h82|h82:=lt_or_ge x2 2
           ·linarith only[bad,f10,f11_1,f19,f31,f33_1,f3_1,f9,g2,h74,h80,h81,h82]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,h82]
            ·linarith only[bad,f10,f16,f17,f19,f31,f3_1,f6_1,f9,f97,h74,h76]
            ·linarith only[bad,f10,f11,f17,f19,f31,f3_1,f6_1,f9,f97,h74,h76,h82]
         ·linarith only[bad,f10,f15,f19,f31,f33,f3_1,f6_1,f9,f97,h74,h76,h80]
        ·obtain h83|h83:=lt_or_ge t 3
         ·linarith only[f13,f6,f97,h83]
         ·linarith only[bad,f10,f13,f15,f16,f20,f31,f4_1,f6_1,f9,h83]
        ·linarith only[bad,f10,f13,f16,f20,f31,f4_1,f6_1,f9,f97,h76]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4_1,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f20,f97]
 ·obtain f20|f20:=f20
  ·obtain h84|h84:=lt_or_ge x7 1
   ·obtain h85|h85:=lt_or_ge ρ 0
    ·linarith only[f13,f19,f31,f6,f8,g8_1,h84,h85]
    ·obtain h86|h86:=lt_or_ge x4 1
     ·linarith only[bad,f10,f113_1,f13,f15,f20,f5,f7,f9,h85,h86]
     ·linarith only[bad,f10,f13,f15,f19_1,f20,f33,f4_1,f9,h85,h86]
   ·obtain h87|h87:=lt_or_ge x3 0
    ·obtain h88|h88:=lt_or_ge x4 2
     ·linarith only[f12_1,f19,f31,f33_1,f6_1,f8,g8,h84,h87,h88]
     ·obtain h89|h89:=lt_or_ge x5 2
      ·linarith only[f12_1,f13,f33,f34_1,f6,f8,h87,h88,h89]
      ·obtain h90|h90:=lt_or_ge x7 2
       ·linarith only[f33,f34,g8_1,h88,h89,h90]
       ·obtain h91|h91:=lt_or_ge ρ (-2)
        ·obtain h92|h92:=lt_or_ge x3 (-1)
         ·obtain h93|h93:=lt_or_ge x1 4
          ·linarith only[f13,f19_1,f31,f8,g2_1,h91,h93]
          ·obtain h94|h94:=lt_or_ge x5 3
           ·linarith only[f13,f19,f31,f34_1,f6,f8,h91,h94]
           ·linarith only[bad,f10,f13,f15,f19_1,f31,f34,f4_1,f6_1,f8,f9,h94]
         ·linarith only[f12,h91,h92]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f34,f4_1,f6_1,f9,h89,h91]
    ·linarith only[bad,f10,f12,f13,f15,f19_1,f20,f4_1,f6_1,f9,g8,h84,h87]
  ·obtain h95|h95:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f19,f31,f5,f6,f9,h95]
   ·obtain h96|h96:=lt_or_ge x1 1
    ·linarith only[bad,f10,f15,f20,f3,f31,f4_1,f6_1,f8,f9,h95,h96]
    ·obtain h97|h97:=lt_or_ge t 2
     ·linarith only[bad,f10,f13,f15,f20,f31,f3_1,f6,f9,g9,gC,h96,h97]
     ·obtain h98|h98:=lt_or_ge x1 2
      ·linarith only[bad,f10,f15,f20,f31,f3_1,f6_1,f9,g2_1,g9,gC,h97,h98]
      ·obtain h99|h99:=lt_or_ge t 3
       ·linarith only[bad,f10,f111,f13,f15,f20,f31,f3_1,f9,g9,gC,h98,h99]
       ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f8,f9,h99]
 ·obtain f20|f20:=f20
  ·obtain h100|h100:=lt_or_ge x5 1
   ·linarith only[bad,f10,f111,f114_1,f13,f14,f15,f19,f20,f5,f9,h100]
   ·obtain h101|h101:=lt_or_ge x3 0
    ·obtain h102|h102:=lt_or_ge x4 2
     ·linarith only[f12_1,f31,f33_1,f8,h101,h102]
     ·linarith only[bad,f10,f13,f15,f19_1,f31,f33,f4_1,f8,f9,h102]
    ·linarith only[bad,f10,f12,f13,f15,f19_1,f20,f34,f4_1,f6_1,f9,h100,h101]
  ·obtain h103|h103:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f31,f5,f6,f9,g9,gC,h103]
   ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f9,g9,gC,h103]
theorem bpSdeep0k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  255069*((8*a+20*ρ-8*τ))+2040362*(H)-80914*(a)-112325*(y)-1959429*(τ)+2449287*(ucQ76 2 τ)+107903*(i)+426875*(m)-1038170*((a%2))+0:=by
 have hL:=bpLdeep0k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep4 s dv info lev)
 linarith only[hL]
theorem bpCdeep0 {j:ℕ} (lev:2≤j) :
 uAC676 ⟨255069,2040362,-80914,-112325,-1959429,2449287,0⟩ bpRdeep0 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=bpSdeep0k0 s div info lev
  norm_num [bpRdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSdeep0k1 s div info lev
  norm_num [bpRdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSdeep0k2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bpRdeep0,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bpSdeep0k3 s div info lev
  norm_num [bpRdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSdeep0k4 s div info lev
  norm_num [bpRdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEdeep0 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:bpRdeep0.total
  ((⟨255069,2040362,-80914,-112325,-1959429,2449287,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRdeep0
   3999978 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRdeep0,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def bpRdeep1 : Rate:=⟨5816317,2909609,4364467,1088896,107903,38338,426875⟩
theorem bpLdeep1k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 2545184*H+1454816*a+107903*i+426875*m-1088896*x0+3463630*xC-365911*y+3637040*ρ-3999982*τ+5816317:=by
 obtain ⟨_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,_,f23,⟨f27,f27_1⟩,_,⟨f29,f29_1⟩,_,_,_,f36,f37,f97,_,⟨_,f110_1⟩,_,f112,⟨f113,f113_1⟩,⟨f114,f114_1⟩,_,_,_,_,⟨gC,_⟩,⟨g1,g1_1⟩,_,_,_,_,_,_,⟨g8,_⟩,⟨g9,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2545184*H-1454816*a-107903*i-426875*m+1088896*x0-3463630*xC+365911*y-3637040*ρ+3999982*τ-5816318 := by clear * - bad0;omega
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
     ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f27,f37,f5,f6,f9,h2]
     ·obtain h3|h3:=lt_or_ge x8 2
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h2,h3]
       ·linarith only[bad,f10,f114,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h2,h3]
       ·linarith only[f114,f97,h2]
       ·linarith only[bad,f10,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h3]
       ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97,h2]
       ·linarith only[f19_1,f97,g9_1,h3]
       ·linarith only[bad,f10,f114,f16,f19_1,f36,f4_1,f6_1,f9,f97,g1_1,h2,h3]
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h2,h3]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h3]
       ·obtain h4|h4:=lt_or_ge t 3
        ·obtain h5|h5:=lt_or_ge ρ 0
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f6,f9,g1,h3,h4]
          ·linarith only[bad,f10,f13,f15,f20_1,f21,f6,f9,g1,h3,h4,h5]
         ·obtain f17|f17|f17:=f17
          ·linarith only[bad,f10,f13,f16,f17,f19_1,f4,f9,g1,h3,h5]
          ·linarith only[bad,f10,f13,f16,f17,f19_1,f36,f6,f9,g1,h3,h4]
          ·linarith only[bad,f10,f13,f17,f19_1,f36,f4,f9,g1,h3,h4,h5]
        ·obtain h6|h6:=lt_or_ge x4 1
         ·linarith only[bad,f10,f13,f16,f19_1,f21,f27_1,f29_1,f4_1,f6_1,f9,h4,h6]
         ·obtain h7|h7:=lt_or_ge x6 2
          ·linarith only[f114_1,h4,h7]
          ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h7]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h3]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h3]
   ·obtain h8|h8:=lt_or_ge x3 0
    ·linarith only[f27_1,f36,h8]
    ·obtain h9|h9:=lt_or_ge x6 1
     ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f36,f5,f6,f9,h9]
     ·obtain h10|h10:=lt_or_ge x8 2
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h10,h9]
       ·linarith only[bad,f10,f114,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h10,h9]
       ·linarith only[f114,f97,h9]
       ·linarith only[bad,f10,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h10]
       ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97,h9]
       ·linarith only[f19_1,f97,g9_1,h10]
       ·linarith only[bad,f10,f114,f16,f19_1,f36,f4_1,f6_1,f9,f97,g1_1,h10,h9]
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h10,h9]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h10]
       ·obtain h11|h11:=lt_or_ge t 3
        ·obtain h12|h12:=lt_or_ge ρ 0
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[bad,f10,f114,f13,f15,f20,f20_1,f21,f4_1,f6_1,f9,h9]
          ·linarith only[bad,f10,f13,f15,f20_1,f21,f6,f9,g1,h10,h11,h12]
         ·obtain f17|f17|f17:=f17
          ·linarith only[bad,f10,f13,f16,f17,f19_1,f4,f9,g1,h10,h12]
          ·linarith only[bad,f10,f13,f16,f17,f19_1,f36,f6,f9,g1,h10,h11]
          ·linarith only[bad,f10,f13,f17,f19_1,f27,f4,f9,g1,h10,h11,h12,h8]
        ·obtain h13|h13:=lt_or_ge x6 2
         ·linarith only[f114_1,h11,h13]
         ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f21,f4_1,f6_1,f9,h13]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h10]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h10]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f13,f19,f37,f6,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f4_1,f5,f9]
   ·linarith only[f112,f19,f23,f37,f7]
   ·linarith only[bad,f10,f13,f15,f19_1,f23,f37,f5,f6,f9,g8,gC]
   ·linarith only[f112,f13,f19,f23,f37,f6,f7]
   ·obtain h14|h14:=lt_or_ge x4 0
    ·linarith only[f29_1,f37,h14]
    ·obtain h15|h15:=lt_or_ge x6 1
     ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f27,f29,f5,f6,f9,h14,h15]
     ·obtain h16|h16:=lt_or_ge x8 2
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h15,h16]
       ·linarith only[bad,f10,f114,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h15,h16]
       ·linarith only[f114,f97,h15]
       ·linarith only[bad,f10,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h16]
       ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97,h15]
       ·linarith only[f19_1,f97,g9_1,h16]
       ·linarith only[bad,f10,f114,f16,f19_1,f27,f37,f4_1,f6_1,f9,f97,g1_1,h15,h16]
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h15,h16]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h16]
       ·obtain h17|h17:=lt_or_ge t 3
        ·obtain h18|h18:=lt_or_ge ρ 0
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f6,f9,g1,h16,h17]
          ·linarith only[bad,f10,f13,f15,f20_1,f21,f6,f9,g1,h16,h17,h18]
         ·obtain f17|f17|f17:=f17
          ·linarith only[bad,f10,f13,f16,f17,f19_1,f4,f9,g1,h16,h18]
          ·linarith only[bad,f10,f13,f16,f17,f19_1,f27,f37,f6,f9,g1,h16,h17]
          ·linarith only[bad,f10,f13,f17,f19_1,f27,f37,f4,f9,g1,h16,h17,h18]
        ·obtain h19|h19:=lt_or_ge x3 3
         ·obtain h20|h20:=lt_or_ge x4 1
          ·linarith only[bad,f10,f13,f16,f19_1,f21,f29_1,f36,f4_1,f6_1,f9,h17,h20]
          ·obtain h21|h21:=lt_or_ge x5 1
           ·linarith only[bad,f10,f113_1,f13,f16,f19_1,f21,f27,f29,f4_1,f6_1,f9,h20,h21]
           ·linarith only[f113,f36,h17,h19,h21]
         ·obtain h22|h22:=lt_or_ge x2 0
          ·obtain h23|h23:=lt_or_ge x4 2
           ·obtain h24|h24:=lt_or_ge t 4
            ·linarith only[bad,f10,f13,f15,f19_1,f21,f27,f4_1,f6,f9,h19,h24]
            ·linarith only[bad,f10,f13,f16,f19_1,f21,f29_1,f36,f4_1,f6_1,f9,h23,h24]
           ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f27,f29,f4_1,f6_1,f9,h23]
          ·linarith only[bad,f10,f12,f13,f15,f16,f19_1,f27,f4_1,f6_1,f9,h19,h22]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h16]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h16]
   ·obtain h25|h25:=lt_or_ge t 1
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[bad,f10,f13,f15,f19,f20,f23,f5,f6,f9,h25]
     ·obtain h26|h26:=lt_or_ge x4 0
      ·obtain f17|f17|f17:=f17
       ·linarith only[f13,f17,f20_1,f23,f36,f37,f6,f7,h26]
       ·linarith only[bad,f10,f13,f16,f17,f20_1,f23,f5,f6,f9,h25]
       ·linarith only[bad,f10,f13,f17,f20_1,f23,f36,f37,f5,f6,f9,h25,h26]
      ·linarith only[bad,f10,f13,f15,f19_1,f20,f27,f29,f5,f6,f9,h25,h26]
    ·obtain h27|h27:=lt_or_ge x6 1
     ·linarith only[f114_1,h25,h27]
     ·obtain h28|h28:=lt_or_ge x8 2
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h27,h28]
       ·linarith only[bad,f10,f114,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h27,h28]
       ·linarith only[f114,f97,h27]
       ·linarith only[bad,f10,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h28]
       ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f4_1,f6_1,f9,f97,h27]
       ·linarith only[f19_1,f97,g9_1,h28]
       ·linarith only[bad,f10,f114,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h27,h28]
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h27,h28]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h28]
       ·obtain h29|h29:=lt_or_ge t 3
        ·obtain h30|h30:=lt_or_ge x4 1
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[f114,f19,f20,f23,f36,f37,g9,h27,h28,h30]
          ·obtain f17|f17|f17:=f17
           ·linarith only[f13,f17,f20_1,f23,f36,f37,f6,g9,h28,h30]
           ·linarith only[bad,f10,f13,f16,f17,f20_1,f23,f6,f9,g1,h28,h29]
           ·linarith only[bad,f10,f13,f17,f20_1,f23,f36,f37,f6,f9,g1,h28,h29,h30]
         ·linarith only[bad,f10,f13,f15,f19_1,f21,f27,f29,f6,f9,g1,h28,h29,h30]
        ·obtain h31|h31:=lt_or_ge x3 3
         ·obtain h32|h32:=lt_or_ge x5 1
          ·linarith only[bad,f10,f113_1,f13,f16,f19_1,f21,f4_1,f6_1,f9,h29,h32]
          ·linarith only[f113,f36,h29,h31,h32]
         ·obtain h33|h33:=lt_or_ge x4 2
          ·linarith only[f37,h31,h33]
          ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f27,f29,f4_1,f6_1,f9,h33]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h28]
       ·linarith only[bad,f10,f13,f15,f19_1,f21,f23,f4_1,f9,g1,h28]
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
    ·obtain h34|h34:=lt_or_ge x1 1
     ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f23,f4_1,f5,f9,h34]
     ·linarith only[f11,f97,h34]
    ·obtain h35|h35:=lt_or_ge x1 2
     ·linarith only[f11_1,f97,h35]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f11,f17,h35]
      ·linarith only[bad,f10,f13,f16,f17,f19_1,f23,f27,f37,f4_1,f6_1,f9]
      ·linarith only[bad,f10,f11,f13,f17,f19_1,f23,f27,f37,f4_1,f6_1,f9,h35]
    ·obtain h36|h36:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h36]
     ·obtain h37|h37:=lt_or_ge x5 0
      ·linarith only[f113_1,f36,f97,h37]
      ·obtain h38|h38:=lt_or_ge x6 1
       ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f36,f5,f6,f9,h38]
       ·linarith only[f114,f97,h38]
    ·obtain h39|h39:=lt_or_ge x4 1
     ·linarith only[bad,f10,f13,f16,f19_1,f23,f27_1,f29_1,f4_1,f6_1,f9,f97,h39]
     ·obtain h40|h40:=lt_or_ge x6 2
      ·linarith only[f114_1,f97,h40]
      ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h40]
    ·obtain h41|h41:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h41]
     ·obtain h42|h42:=lt_or_ge x5 0
      ·obtain h43|h43:=lt_or_ge x8 1
       ·linarith only[bad,f10,f113_1,f14,f15,f19_1,f36,f4_1,f6_1,f9,g1_1,h42,h43]
       ·linarith only[bad,f10,f113_1,f16,f19,f23,f36,f6_1,f9,f97,g1,h42,h43]
      ·obtain h44|h44:=lt_or_ge x6 1
       ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f36,f5,f6,f9,h44]
       ·linarith only[bad,f10,f113,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,h42,h44]
    ·obtain h45|h45:=lt_or_ge x8 2
     ·linarith only[f19_1,f97,g9_1,h45]
     ·obtain h46|h46:=lt_or_ge t 3
      ·obtain h47|h47:=lt_or_ge ρ 0
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f6,f9,g1,h45,h46]
        ·linarith only[bad,f10,f13,f15,f20_1,f23,f6,f9,g1,h45,h46,h47]
       ·obtain f17|f17|f17:=f17
        ·linarith only[bad,f10,f13,f16,f17,f19_1,f9,f97,g1,h45,h47]
        ·linarith only[bad,f10,f13,f16,f17,f19_1,f27,f37,f6,f9,g1,h45,h46]
        ·linarith only[bad,f10,f13,f17,f19_1,f36,f9,f97,g1,h45,h46,h47]
      ·obtain h48|h48:=lt_or_ge x4 1
       ·linarith only[bad,f10,f13,f16,f19_1,f23,f27_1,f29_1,f4_1,f6_1,f9,h46,h48]
       ·obtain h49|h49:=lt_or_ge x6 2
        ·linarith only[f114_1,h46,h49]
        ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h49]
    ·obtain h50|h50:=lt_or_ge x2 1
     ·obtain h51|h51:=lt_or_ge x4 0
      ·linarith only[f29_1,f37,h51]
      ·obtain h52|h52:=lt_or_ge x5 0
       ·linarith only[bad,f10,f113_1,f13,f16,f19_1,f27,f37,f4_1,f6_1,f9,f97,h52]
       ·linarith only[bad,f10,f113,f13,f15,f16,f19_1,f4_1,f9,f97,h52]
     ·linarith only[bad,f10,f12,f13,f16,f19_1,f36,f4_1,f5,f6_1,f9,h50]
    ·obtain h53|h53:=lt_or_ge x2 0
     ·obtain h54|h54:=lt_or_ge x6 2
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f12_1,f13,f15,f20,f20_1,f23,f4_1,f9,h53]
       ·obtain h55|h55:=lt_or_ge x8 2
        ·linarith only[bad,f10,f12_1,f15,f19_1,f20,f23,f4_1,f9,g1_1,h53,h55]
        ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f20_1,f23,f6,f9,g1,h53,h54,h55]
      ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h54]
     ·linarith only[f12,f97,h53]
    ·linarith only[f19,f97]
    ·linarith only[f19_1,f97]
   ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
    ·obtain h56|h56:=lt_or_ge x1 1
     ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f23,f4_1,f5,f9,h56]
     ·linarith only[f11,f97,h56]
    ·obtain h57|h57:=lt_or_ge x1 2
     ·linarith only[f11_1,f97,h57]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f11,f17,h57]
      ·linarith only[bad,f10,f13,f16,f17,f19_1,f23,f36,f4_1,f6_1,f9]
      ·linarith only[bad,f10,f11,f13,f17,f19_1,f23,f36,f4_1,f6_1,f9,h57]
    ·obtain h58|h58:=lt_or_ge x3 0
     ·linarith only[f27_1,f36,h58]
     ·obtain h59|h59:=lt_or_ge x5 0
      ·linarith only[f113_1,f36,f97,h59]
      ·obtain h60|h60:=lt_or_ge x6 1
       ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f27,f5,f6,f9,h58,h60]
       ·linarith only[f114,f97,h60]
    ·obtain h61|h61:=lt_or_ge x6 2
     ·linarith only[f114_1,f97,h61]
     ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h61]
    ·obtain h62|h62:=lt_or_ge x3 0
     ·linarith only[f27_1,f36,h62]
     ·obtain h63|h63:=lt_or_ge x5 0
      ·obtain h64|h64:=lt_or_ge x8 1
       ·linarith only[bad,f10,f113_1,f14,f15,f19_1,f36,f4_1,f6_1,f9,g1_1,h63,h64]
       ·linarith only[bad,f10,f113_1,f16,f19,f23,f27,f6_1,f9,f97,g1,h62,h63,h64]
      ·obtain h65|h65:=lt_or_ge x6 1
       ·linarith only[bad,f10,f114_1,f13,f15,f19_1,f23,f27,f5,f6,f9,h62,h65]
       ·linarith only[bad,f10,f113,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,h63,h65]
    ·obtain h66|h66:=lt_or_ge x8 2
     ·linarith only[f19_1,f97,g9_1,h66]
     ·obtain h67|h67:=lt_or_ge t 3
      ·obtain h68|h68:=lt_or_ge ρ 0
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f6,f9,g1,h66,h67]
        ·linarith only[bad,f10,f13,f15,f20_1,f23,f6,f9,g1,h66,h67,h68]
       ·obtain f17|f17|f17:=f17
        ·linarith only[bad,f10,f13,f16,f17,f19_1,f9,f97,g1,h66,h68]
        ·linarith only[bad,f10,f13,f16,f17,f19_1,f36,f6,f9,g1,h66,h67]
        ·linarith only[bad,f10,f13,f17,f19_1,f36,f9,f97,g1,h66,h67,h68]
      ·obtain h69|h69:=lt_or_ge x6 2
       ·linarith only[f114_1,h67,h69]
       ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h69]
    ·obtain h70|h70:=lt_or_ge x2 1
     ·obtain h71|h71:=lt_or_ge x3 0
      ·linarith only[f27_1,f36,h71]
      ·obtain h72|h72:=lt_or_ge x5 0
       ·linarith only[bad,f10,f113_1,f13,f16,f19_1,f27,f4_1,f6_1,f9,f97,h71,h72]
       ·linarith only[bad,f10,f113,f13,f15,f16,f19_1,f4_1,f9,f97,h72]
     ·linarith only[bad,f10,f12,f13,f16,f19_1,f36,f4_1,f5,f6_1,f9,h70]
    ·obtain h73|h73:=lt_or_ge x2 0
     ·obtain h74|h74:=lt_or_ge x6 2
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f12_1,f13,f15,f20,f20_1,f23,f4_1,f9,h73]
       ·obtain h75|h75:=lt_or_ge x8 2
        ·linarith only[bad,f10,f12_1,f15,f19_1,f20,f23,f9,g1,g9_1,h73,h75]
        ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f20_1,f23,f6,f9,g1,h73,h74,h75]
      ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h74]
     ·linarith only[f12,f97,h73]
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
    ·obtain h76|h76:=lt_or_ge x1 1
     ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f23,f4_1,f5,f9,h76]
     ·linarith only[f11,f97,h76]
    ·obtain h77|h77:=lt_or_ge x1 2
     ·linarith only[f11_1,f97,h77]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f11,f17,h77]
      ·linarith only[bad,f10,f13,f16,f17,f19_1,f23,f27,f37,f4_1,f6_1,f9]
      ·linarith only[bad,f10,f11,f13,f17,f19_1,f23,f27,f37,f4_1,f6_1,f9,h77]
    ·obtain h78|h78:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h78]
     ·obtain h79|h79:=lt_or_ge x5 0
      ·linarith only[f113_1,f27,f37,f97,h79]
      ·obtain h80|h80:=lt_or_ge x3 1
       ·linarith only[bad,f10,f113,f13,f15,f19_1,f23,f36,f5,f6,f9,h79,h80]
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f27,f4_1,f6_1,f9,h80]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f27,f4_1,f6,f9,f97,h80]
    ·obtain h81|h81:=lt_or_ge x3 3
     ·obtain h82|h82:=lt_or_ge x4 1
      ·linarith only[bad,f10,f13,f16,f19_1,f23,f29_1,f36,f4_1,f6_1,f9,f97,h82]
      ·obtain h83|h83:=lt_or_ge x5 1
       ·linarith only[bad,f10,f113_1,f13,f16,f19_1,f23,f27,f29,f4_1,f6_1,f9,h82,h83]
       ·linarith only[f113,f36,f97,h81,h83]
     ·obtain h84|h84:=lt_or_ge x2 0
      ·obtain h85|h85:=lt_or_ge x4 2
       ·obtain h86|h86:=lt_or_ge t 4
        ·linarith only[bad,f10,f13,f15,f19_1,f23,f27,f4_1,f6,f9,h81,h86]
        ·linarith only[bad,f10,f13,f16,f19_1,f23,f29_1,f36,f4_1,f6_1,f9,h85,h86]
       ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f27,f29,f4_1,f6_1,f9,h85]
      ·linarith only[bad,f10,f12,f13,f15,f16,f19_1,f27,f4_1,f6_1,f9,h81,h84]
    ·obtain h87|h87:=lt_or_ge x4 0
     ·linarith only[f29_1,f37,h87]
     ·obtain h88|h88:=lt_or_ge x5 0
      ·obtain h89|h89:=lt_or_ge x8 1
       ·linarith only[bad,f10,f113_1,f14,f15,f19_1,f27,f37,f4_1,f6_1,f9,g1_1,h88,h89]
       ·linarith only[bad,f10,f113_1,f16,f19,f23,f27,f37,f6_1,f9,f97,g1,h88,h89]
      ·obtain h90|h90:=lt_or_ge x3 1
       ·linarith only[bad,f10,f113,f13,f15,f19_1,f23,f36,f5,f6,f9,h88,h90]
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f27,f4_1,f6_1,f9,h90]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f27,f4_1,f6_1,f9,f97,h90]
    ·obtain h91|h91:=lt_or_ge x8 2
     ·linarith only[f19_1,f97,g9_1,h91]
     ·obtain h92|h92:=lt_or_ge t 3
      ·obtain h93|h93:=lt_or_ge ρ 0
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f23,f6,f9,g1,h91,h92]
        ·linarith only[bad,f10,f13,f15,f20_1,f23,f6,f9,g1,h91,h92,h93]
       ·obtain f17|f17|f17:=f17
        ·linarith only[bad,f10,f13,f16,f17,f19_1,f9,f97,g1,h91,h93]
        ·linarith only[bad,f10,f13,f16,f17,f19_1,f27,f37,f6,f9,g1,h91,h92]
        ·linarith only[bad,f10,f13,f17,f19_1,f27,f37,f9,f97,g1,h91,h92,h93]
      ·obtain h94|h94:=lt_or_ge x3 3
       ·obtain h95|h95:=lt_or_ge x4 1
        ·linarith only[bad,f10,f13,f16,f19_1,f23,f29_1,f36,f4_1,f6_1,f9,h92,h95]
        ·obtain h96|h96:=lt_or_ge x5 1
         ·linarith only[bad,f10,f113_1,f13,f16,f19_1,f23,f27,f29,f4_1,f6_1,f9,h95,h96]
         ·linarith only[f113,f36,h92,h94,h96]
       ·obtain h97|h97:=lt_or_ge x2 0
        ·obtain h98|h98:=lt_or_ge x4 2
         ·obtain h99|h99:=lt_or_ge t 4
          ·linarith only[bad,f10,f13,f15,f19_1,f23,f27,f4_1,f6,f9,h94,h99]
          ·linarith only[bad,f10,f13,f16,f19_1,f23,f29_1,f36,f4_1,f6_1,f9,h98,h99]
         ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f27,f29,f4_1,f6_1,f9,h98]
        ·linarith only[bad,f10,f12,f13,f15,f16,f19_1,f27,f4_1,f6_1,f9,h94,h97]
    ·obtain h100|h100:=lt_or_ge x2 1
     ·obtain h101|h101:=lt_or_ge x4 0
      ·linarith only[f29_1,f37,h101]
      ·obtain h102|h102:=lt_or_ge x5 0
       ·linarith only[bad,f10,f113_1,f13,f16,f19_1,f27,f37,f4_1,f6_1,f9,f97,h102]
       ·linarith only[bad,f10,f113,f13,f15,f16,f19_1,f4_1,f9,f97,h102]
     ·linarith only[bad,f10,f12,f13,f16,f19_1,f27,f37,f4_1,f5,f6_1,f9,h100]
    ·obtain h103|h103:=lt_or_ge x2 0
     ·obtain h104|h104:=lt_or_ge x6 2
      ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
       ·linarith only[bad,f10,f12_1,f13,f15,f20,f20_1,f23,f4_1,f9,h103]
       ·obtain h105|h105:=lt_or_ge x8 2
        ·linarith only[bad,f10,f12_1,f15,f19_1,f20,f23,f4_1,f9,g9_1,h103,h105]
        ·linarith only[bad,f10,f114_1,f12_1,f13,f15,f20_1,f23,f6,f9,g1,h103,h104,h105]
      ·linarith only[bad,f10,f114,f13,f15,f16,f19_1,f23,f4_1,f6_1,f9,h104]
     ·linarith only[f12,f97,h103]
    ·linarith only[f19,f97]
    ·linarith only[f19_1,f97]
   ·obtain h106|h106:=lt_or_ge t 1
    ·obtain h107|h107:=lt_or_ge x3 (-1)
     ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·linarith only[f13,f14,f19,f20,f36,f6,f7,h107]
      ·obtain h108|h108:=lt_or_ge ρ 1
       ·linarith only[f14,f20_1,f23,f36,f6,h107,h108]
       ·obtain f17|f17|f17:=f17
        ·obtain h109|h109:=lt_or_ge x1 2
         ·linarith only[f11_1,f13,f20_1,f36,f6,f7,h107,h108,h109]
         ·linarith only[f11,f17,h109]
        ·obtain h110|h110:=lt_or_ge x1 3
         ·linarith only[f11_1,f17,h110]
         ·obtain h111|h111:=lt_or_ge x3 (-4)
          ·obtain h112|h112:=lt_or_ge x4 (-2)
           ·linarith only[bad,f10,f13,f14,f16,f20_1,f36,f37,f5,f6,f9,h106,h112]
           ·linarith only[f29,h111,h112]
          ·linarith only[bad,f10,f11,f13,f16,f19_1,f27,f5,f6,f9,h106,h110,h111]
        ·linarith only[bad,f10,f13,f14,f17,f19_1,f5,f6,f9,h106,h108]
     ·obtain h113|h113:=lt_or_ge x4 0
      ·linarith only[f37,h107,h113]
      ·linarith only[bad,f10,f13,f15,f19_1,f23,f27,f29,f5,f6,f9,h106,h113]
    ·obtain h114|h114:=lt_or_ge x6 1
     ·linarith only[f114_1,h106,h114]
     ·obtain h115|h115:=lt_or_ge x8 2
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h114,h115]
       ·obtain h116|h116:=lt_or_ge x1 2
        ·linarith only[f11_1,f97,h116]
        ·linarith only[bad,f10,f11,f114,f16,f19_1,f23,f4_1,f6_1,f9,g1_1,h114,h115,h116]
       ·linarith only[f114,f97,h114]
       ·linarith only[bad,f10,f14,f15,f16,f19_1,f4_1,f6_1,f9,f97,g1_1,h115]
       ·obtain h117|h117:=lt_or_ge x8 1
        ·linarith only[bad,f10,f114,f14,f15,f16,f19_1,f4_1,f6_1,f9,g1_1,h114,h117]
        ·linarith only[bad,f10,f114,f15,f16,f19_1,f23,f6_1,f9,f97,g1,h114,h117]
       ·linarith only[f19_1,f97,g9_1,h115]
       ·linarith only[bad,f10,f114,f16,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h114,h115]
       ·linarith only[bad,f10,f114,f15,f19_1,f23,f4_1,f6_1,f9,f97,g1_1,h114,h115]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
      ·obtain h118|h118:=lt_or_ge t 3
       ·obtain h119|h119:=lt_or_ge x4 1
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f114,f19,f20,f23,f36,f37,f6,g9,h114,h115,h119]
         ·obtain f17|f17|f17:=f17
          ·linarith only[f13,f17,f20_1,f23,f36,f37,f6,g9,h115,h119]
          ·linarith only[bad,f10,f13,f16,f17,f19_1,f23,f6,f9,g1,h115,h118]
          ·linarith only[bad,f10,f114,f13,f17,f20_1,f23,f36,f37,f9,g1,g9,h114,h115,h119]
        ·linarith only[bad,f10,f13,f15,f19_1,f23,f27,f29,f6,f9,g1,h115,h118,h119]
       ·obtain h120|h120:=lt_or_ge x3 3
        ·obtain h121|h121:=lt_or_ge x5 1
         ·linarith only[bad,f10,f113_1,f13,f16,f19_1,f23,f4_1,f6_1,f9,h118,h121]
         ·linarith only[f113,f36,h118,h120,h121]
        ·obtain h122|h122:=lt_or_ge x4 2
         ·linarith only[f37,h120,h122]
         ·linarith only[bad,f10,f13,f15,f16,f19_1,f23,f27,f29,f4_1,f6_1,f9,h122]
theorem bpSdeep1k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  181852*((8*a+20*ρ-8*τ))+2545184*(H)-365911*(y)-2545166*(τ)+3463630*(ucQ76 2 τ)+107903*(i)+426875*(m)-1088896*((a%2))+5816317:=by
 have hL:=bpLdeep1k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep0 s dv info lev)
 linarith only[hL]
theorem bpLdeep1k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bpHdeep1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0 ≤ 2545184*H+1454816*a+107903*i+426875*m-1088896*x0+3463630*xC-365911*y+3637040*ρ-3999982*τ+2909609:=by
 obtain ⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,f21,f22,f26,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,_,⟨f35,f35_1⟩,_,_,_,f42,f43,f97,_,_,⟨f111,_⟩,_,_,⟨_,f114_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g3,_⟩,⟨g4,_⟩,_,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2545184*H-1454816*a-107903*i-426875*m+1088896*x0-3463630*xC+365911*y-3637040*ρ+3999982*τ-2909610 := by clear * - bad0;omega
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
     ·linarith only[bad,f10,f13,f15,f20_1,f42,f5,f7,f9,h16]
    ·linarith only[f20,f42]
   ·linarith only[f13,f19,f42,f6,f7]
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·obtain h17|h17:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f15,f20_1,f21,f42,f4_1,f8,f9,h17]
     ·linarith only[bad,f10,f13,f15,f20,f20_1,f5,f7,f9,h17]
    ·linarith only[f20,f26,f42,f7]
   ·linarith only[f19,f26,f42,f7,f8]
   ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
    ·linarith only[f13,f20_1,f42,f6,f7,f8]
    ·linarith only[f13,f19_1,f20,f42,f6,f7]
   ·linarith only[f13,f19,f26,f42,f6,f7,f8]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h18|h18:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f13,f15,f20_1,f21,f43,f4_1,f9,h18]
      ·linarith only[bad,f10,f13,f15,f20_1,f42,f43,f5,f6_1,f9,h18]
     ·linarith only[f20,f43]
    ·linarith only[f13,f19,f43,f6,f7]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h19|h19:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f15,f20_1,f21,f43,f4_1,f8,f9,h19]
      ·linarith only[bad,f10,f13,f15,f20,f20_1,f42,f5,f6_1,f9,h19]
     ·linarith only[f20,f26,f43,f7]
    ·linarith only[f19,f26,f43,f7,f8]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f20_1,f43,f6,f7,f8]
     ·linarith only[f13,f19_1,f20,f43,f6,f7]
    ·linarith only[f13,f26,f42,f43,f6,f7,f8]
    ·obtain h20|h20:=lt_or_ge x1 1
     ·obtain h21|h21:=lt_or_ge x6 0
      ·linarith only[f35_1,f43,h21]
      ·obtain h22|h22:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h23|h23:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h22,h23]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f43,f5,f6_1,f9,h23]
        ·obtain h24|h24:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,h24]
         ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f43,f5,f6,f9,h22,h24]
       ·obtain h25|h25:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f3,f31_1,f33,f43,f4_1,f6_1,f9,h20,h25]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f4_1,f6_1,f9,g2_1,h20,h22]
         ·obtain h26|h26:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,h26]
          ·linarith only[bad,f10,f11,f16,f19_1,f31,f4_1,f6_1,f9,g2_1,h20,h22,h25,h26]
     ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
      ·obtain h27|h27:=lt_or_ge x2 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f4_1,f9,h20]
        ·linarith only[f11_1,f20,h27]
       ·linarith only[f11,f97,h27]
      ·obtain h28|h28:=lt_or_ge x2 2
       ·linarith only[f11_1,f97,h28]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f11,f17,h28]
        ·obtain h29|h29:=lt_or_ge x2 3
         ·linarith only[f11_1,f17,h29]
         ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f42,f4_1,f6_1,f9,h29]
        ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f42,f4_1,f6_1,f9,h28]
      ·obtain h30|h30:=lt_or_ge x3 0
       ·linarith only[f31_1,f42,f97,h30]
       ·obtain h31|h31:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h20,h31]
        ·linarith only[f32,f97,h31]
      ·obtain h32|h32:=lt_or_ge x1 3
       ·obtain h33|h33:=lt_or_ge x4 2
        ·linarith only[f32_1,f97,h33]
        ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h32,h33]
       ·obtain h34|h34:=lt_or_ge x3 2
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,f26,f31_1,g2,h32,h34]
         ·obtain h35|h35:=lt_or_ge x4 2
          ·linarith only[f32_1,f97,h35]
          ·obtain f17|f17|f17:=f17
           ·obtain h36|h36:=lt_or_ge x2 2
            ·linarith only[bad,f10,f11_1,f15,f20_1,f21,f31_1,f32,f3_1,f6_1,f9,h32,h34,h35,h36]
            ·linarith only[f11,f17,h36]
           ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f32,f4_1,f6_1,f9,h35]
           ·linarith only[bad,f10,f13,f17,f19_1,f21,f31_1,f32,f4_1,f6_1,f9,h34,h35]
        ·obtain h37|h37:=lt_or_ge x5 4
         ·linarith only[bad,f10,f13,f15,f19_1,f21,f31,f33_1,f3_1,f6,f9,h32,h34,h37]
         ·obtain h38|h38:=lt_or_ge x6 2
          ·linarith only[f35_1,h37,h38]
          ·obtain h39|h39:=lt_or_ge x1 4
           ·obtain h40|h40:=lt_or_ge t 4
            ·linarith only[bad,f10,f13,f15,f19_1,f21,f33,f3_1,f6,f9,h32,h37,h40]
            ·linarith only[bad,f10,f15,f19_1,f21,f31,f3_1,f6_1,f9,g2_1,h34,h39,h40]
           ·obtain h41|h41:=lt_or_ge t 5
            ·obtain h42|h42:=lt_or_ge ρ (-1)
             ·linarith only[bad,f10,f13,f15,f19,f21,f3_1,f6,f9,h39,h41,h42]
             ·linarith only[bad,f10,f13,f15,f19_1,f33,f3_1,f6,f9,h37,h39,h41,h42]
            ·obtain h43|h43:=lt_or_ge x1 5
             ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h41,h43]
             ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h43]
      ·obtain h44|h44:=lt_or_ge x3 0
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[f19,f20,f26,f31_1,g2,h20,h44]
        ·obtain h45|h45:=lt_or_ge x6 0
         ·linarith only[f35_1,f43,h45]
         ·obtain h46|h46:=lt_or_ge xC 1
          ·linarith only[f16,f20_1,f26,f31_1,g2,h20,h44,h46]
          ·linarith only[bad,f10,f20_1,f26,f31_1,f33,f3_1,f43,f6_1,f9,f97,h20,h44,h46]
       ·obtain h47|h47:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h20,h47]
        ·linarith only[bad,f10,f15,f21,f26,f31,f32,f3_1,f6_1,f9,f97,h20,h44,h47]
      ·obtain h48|h48:=lt_or_ge x1 2
       ·linarith only[f19_1,f97,g2_1,h48]
       ·obtain h49|h49:=lt_or_ge t 3
        ·obtain h50|h50:=lt_or_ge ρ 0
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f6,f9,h48,h49]
          ·linarith only[f20,f20_1,f21,f6,h49,h50]
         ·obtain h51|h51:=lt_or_ge x6 0
          ·linarith only[f35_1,f43,h51]
          ·obtain h52|h52:=lt_or_ge x2 2
           ·obtain h53|h53:=lt_or_ge x3 1
            ·linarith only[f11_1,f31_1,f97,h50,h52,h53]
            ·obtain h54|h54:=lt_or_ge x5 2
             ·linarith only[f13,f31,f33_1,f6,f97,h53,h54]
             ·obtain h55|h55:=lt_or_ge x6 1
              ·linarith only[f35_1,h54,h55]
              ·obtain h56|h56:=lt_or_ge τ 2
               ·linarith only[bad,f10,f13,f15,f19_1,f3_1,f9,f97,h48,h50,h56]
               ·linarith only[bad,f10,f13,f15,f19_1,f31,f3_1,f6,f9,h48,h49,h53,h56]
           ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f3_1,f43,f6,f9,h48,h49,h52]
        ·obtain h57|h57:=lt_or_ge x1 3
         ·obtain h58|h58:=lt_or_ge x4 2
          ·linarith only[f32_1,h49,h58]
          ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f3_1,f6_1,f9,g2_1,h57,h58]
         ·obtain h59|h59:=lt_or_ge x3 2
          ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[f19,f20,f26,f31_1,g2,h57,h59]
           ·obtain h60|h60:=lt_or_ge x4 2
            ·linarith only[f32_1,h49,h60]
            ·obtain f17|f17|f17:=f17
             ·obtain h61|h61:=lt_or_ge x2 2
              ·linarith only[bad,f10,f11_1,f15,f20_1,f21,f31_1,f32,f3_1,f6_1,f9,h57,h59,h60,h61]
              ·linarith only[f11,f17,h61]
             ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f32,f4_1,f6_1,f9,h60]
             ·linarith only[bad,f10,f13,f17,f19_1,f21,f31_1,f32,f4_1,f6_1,f9,h59,h60]
          ·obtain h62|h62:=lt_or_ge x5 4
           ·linarith only[bad,f10,f13,f15,f19_1,f21,f31,f33_1,f3_1,f6,f9,h57,h59,h62]
           ·obtain h63|h63:=lt_or_ge x6 2
            ·linarith only[f35_1,h62,h63]
            ·obtain h64|h64:=lt_or_ge x1 4
             ·obtain h65|h65:=lt_or_ge t 4
              ·linarith only[bad,f10,f13,f15,f19_1,f21,f33,f3_1,f6,f9,h57,h62,h65]
              ·linarith only[bad,f10,f15,f19_1,f21,f31,f3_1,f6_1,f9,g2_1,h59,h64,h65]
             ·obtain h66|h66:=lt_or_ge t 5
              ·obtain h67|h67:=lt_or_ge ρ (-1)
               ·linarith only[bad,f10,f13,f15,f19,f21,f3_1,f6,f9,h64,h66,h67]
               ·linarith only[bad,f10,f13,f15,f19_1,f33,f3_1,f6,f9,h62,h64,h66,h67]
              ·obtain h68|h68:=lt_or_ge x1 5
               ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h66,h68]
               ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h68]
      ·obtain f17|f17|f17:=f17
       ·obtain h69|h69:=lt_or_ge x2 2
        ·obtain h70|h70:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,g2,h20,h70]
         ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f32,f4_1,f6_1,f9,f97,h69,h70]
        ·linarith only[f11,f17,h69]
       ·linarith only[bad,f10,f13,f16,f17,f19_1,f33,f43,f4_1,f6_1,f9,f97]
       ·linarith only[bad,f10,f13,f17,f19_1,f3_1,f42,f4_1,f6_1,f9,f97,h20]
      ·obtain h71|h71:=lt_or_ge x3 2
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f4_1,f9,f97]
        ·obtain h72|h72:=lt_or_ge x1 3
         ·obtain h73|h73:=lt_or_ge x4 2
          ·linarith only[f20,f20_1,f21,f32_1,f6,f97,h73]
          ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f4_1,f6_1,f9,g2_1,h72,h73]
         ·obtain h74|h74:=lt_or_ge t 4
          ·linarith only[f20_1,f21,f31_1,f6,f97,g2,h71,h72,h74]
          ·obtain h75|h75:=lt_or_ge x5 3
           ·linarith only[bad,f10,f16,f20_1,f21,f33_1,f3_1,f6_1,f9,f97,h72,h74,h75]
           ·obtain h76|h76:=lt_or_ge xC 1
            ·linarith only[bad,f10,f16,f20_1,f21,f31_1,f3_1,f6_1,f9,h71,h72,h74,h76]
            ·linarith only[bad,f10,f16,f20_1,f21,f31_1,f4_1,f9,f97,h71,h76]
       ·obtain h77|h77:=lt_or_ge x5 4
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f31,f4_1,f9,h71]
         ·linarith only[bad,f10,f13,f15,f19_1,f20,f31,f33_1,f4_1,f6,f9,h71,h77]
        ·obtain h78|h78:=lt_or_ge x6 2
         ·linarith only[f35_1,h77,h78]
         ·obtain h79|h79:=lt_or_ge x1 4
          ·obtain h80|h80:=lt_or_ge t 4
           ·linarith only[bad,f10,f13,f15,f19_1,f21,f33,f4_1,f6,f9,h77,h80]
           ·linarith only[bad,f10,f15,f19_1,f21,f3,f31,f4_1,f6_1,f9,h71,h79,h80]
          ·obtain h81|h81:=lt_or_ge t 5
           ·obtain h82|h82:=lt_or_ge ρ (-1)
            ·linarith only[bad,f10,f13,f15,f19,f21,f3_1,f6,f9,h79,h81,h82]
            ·linarith only[bad,f10,f13,f15,f19_1,f31,f3_1,f6,f9,h71,h79,h81,h82]
           ·obtain h83|h83:=lt_or_ge x1 5
            ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h81,h83]
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h83]
      ·linarith only[f19,f97]
      ·linarith only[f19_1,f97]
    ·obtain h84|h84:=lt_or_ge x1 1
     ·obtain h85|h85:=lt_or_ge x5 0
      ·linarith only[f33_1,f42,h85]
      ·obtain h86|h86:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h87|h87:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h86,h87]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f5,f6_1,f9,h85,h87]
        ·obtain h88|h88:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,h88]
         ·linarith only[bad,f10,f11,f13,f16,f19_1,f42,f5,f6,f9,h86,h88]
       ·obtain h89|h89:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f31_1,f42,f4_1,f6_1,f9,g2_1,h84,h89]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f4_1,f6_1,f9,g2_1,h84,h86]
         ·obtain h90|h90:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,h90]
          ·linarith only[bad,f10,f11,f16,f19_1,f3,f31,f4_1,f6_1,f9,h84,h86,h89,h90]
     ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
      ·obtain h91|h91:=lt_or_ge x2 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f4_1,f9,h84]
        ·linarith only[f11_1,f20,h91]
       ·linarith only[f11,f97,h91]
      ·obtain h92|h92:=lt_or_ge x2 2
       ·linarith only[f11_1,f97,h92]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f11,f17,h92]
        ·obtain h93|h93:=lt_or_ge x2 3
         ·linarith only[f11_1,f17,h93]
         ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f42,f4_1,f6_1,f9,h93]
        ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f42,f4_1,f6_1,f9,h92]
      ·obtain h94|h94:=lt_or_ge x3 0
       ·linarith only[f31_1,f42,f97,h94]
       ·obtain h95|h95:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h84,h95]
        ·linarith only[f32,f97,h95]
      ·obtain h96|h96:=lt_or_ge x1 3
       ·obtain h97|h97:=lt_or_ge x4 2
        ·linarith only[f32_1,f97,h97]
        ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h96,h97]
       ·obtain h98|h98:=lt_or_ge x3 2
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,f26,f31_1,g2,h96,h98]
         ·obtain h99|h99:=lt_or_ge x4 2
          ·linarith only[f32_1,f97,h99]
          ·obtain f17|f17|f17:=f17
           ·obtain h100|h100:=lt_or_ge x2 2
            ·linarith only[bad,f10,f11_1,f15,f20_1,f21,f31_1,f32,f3_1,f6_1,f9,h100,h96,h98,h99]
            ·linarith only[f11,f17,h100]
           ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f32,f4_1,f6_1,f9,h99]
           ·linarith only[bad,f10,f13,f17,f19_1,f21,f31_1,f32,f4_1,f6_1,f9,h98,h99]
        ·obtain h101|h101:=lt_or_ge x5 4
         ·linarith only[bad,f10,f13,f15,f19_1,f21,f31,f33_1,f3_1,f6,f9,h101,h96,h98]
         ·obtain h102|h102:=lt_or_ge x1 4
          ·obtain h103|h103:=lt_or_ge t 4
           ·linarith only[bad,f10,f13,f15,f19_1,f21,f33,f3_1,f6,f9,h101,h103,h96]
           ·linarith only[bad,f10,f15,f19_1,f21,f31,f3_1,f6_1,f9,g2_1,h102,h103,h98]
          ·obtain h104|h104:=lt_or_ge t 5
           ·obtain h105|h105:=lt_or_ge ρ (-1)
            ·linarith only[bad,f10,f13,f15,f19,f21,f3_1,f6,f9,h102,h104,h105]
            ·linarith only[bad,f10,f13,f15,f19_1,f33,f3_1,f6,f9,h101,h102,h104,h105]
           ·obtain h106|h106:=lt_or_ge x1 5
            ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h104,h106]
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h106]
      ·obtain h107|h107:=lt_or_ge x3 0
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[f19,f20,f26,f31_1,g2,h107,h84]
        ·obtain h108|h108:=lt_or_ge x5 0
         ·linarith only[f33_1,f42,h108]
         ·obtain h109|h109:=lt_or_ge xC 1
          ·linarith only[f16,f20_1,f26,f31_1,g2,h107,h109,h84]
          ·linarith only[bad,f10,f20_1,f26,f31_1,f3_1,f42,f6_1,f9,f97,h107,h109,h84]
       ·obtain h110|h110:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h110,h84]
        ·linarith only[bad,f10,f15,f21,f26,f31,f32,f3_1,f6_1,f9,f97,h107,h110,h84]
      ·obtain h111|h111:=lt_or_ge x1 2
       ·linarith only[f19_1,f97,g2_1,h111]
       ·obtain h112|h112:=lt_or_ge t 3
        ·obtain h113|h113:=lt_or_ge x6 1
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[f13,f19,f20,f21,f33_1,f43,f6,f97,h113]
          ·obtain h114|h114:=lt_or_ge x2 2
           ·linarith only[f11_1,f13,f20_1,f21,f33_1,f43,f6,f97,h113,h114]
           ·linarith only[bad,f10,f11,f13,f16,f19_1,f42,f6,f9,g1,h111,h112,h114]
         ·obtain h115|h115:=lt_or_ge x2 1
          ·linarith only[bad,f10,f13,f15,f19_1,f21,f3_1,f6,f9,gdv,h111,h112,h115]
          ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f35,f3_1,f6,f9,h111,h112,h113,h115]
        ·obtain h116|h116:=lt_or_ge x1 3
         ·obtain h117|h117:=lt_or_ge x4 2
          ·linarith only[f32_1,h112,h117]
          ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f3_1,f6_1,f9,g2_1,h116,h117]
         ·obtain h118|h118:=lt_or_ge x3 2
          ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[f19,f20,f26,f31_1,g2,h116,h118]
           ·obtain h119|h119:=lt_or_ge x4 2
            ·linarith only[f32_1,h112,h119]
            ·obtain f17|f17|f17:=f17
             ·obtain h120|h120:=lt_or_ge x2 2
              ·linarith only[bad,f10,f11_1,f15,f20_1,f21,f31_1,f32,f3_1,f6_1,f9,h116,h118,h119,h120]
              ·linarith only[f11,f17,h120]
             ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f32,f4_1,f6_1,f9,h119]
             ·linarith only[bad,f10,f13,f17,f19_1,f21,f31_1,f32,f4_1,f6_1,f9,h118,h119]
          ·obtain h121|h121:=lt_or_ge x5 4
           ·linarith only[bad,f10,f13,f15,f19_1,f21,f31,f33_1,f3_1,f6,f9,h116,h118,h121]
           ·obtain h122|h122:=lt_or_ge x1 4
            ·obtain h123|h123:=lt_or_ge t 4
             ·linarith only[bad,f10,f13,f15,f19_1,f21,f33,f3_1,f6,f9,h116,h121,h123]
             ·linarith only[bad,f10,f15,f19_1,f21,f31,f3_1,f6_1,f9,g2_1,h118,h122,h123]
            ·obtain h124|h124:=lt_or_ge t 5
             ·obtain h125|h125:=lt_or_ge ρ (-1)
              ·linarith only[bad,f10,f13,f15,f19,f21,f3_1,f6,f9,h122,h124,h125]
              ·linarith only[bad,f10,f13,f15,f19_1,f33,f3_1,f6,f9,h121,h122,h124,h125]
             ·obtain h126|h126:=lt_or_ge x1 5
              ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h124,h126]
              ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h126]
      ·obtain f17|f17|f17:=f17
       ·obtain h127|h127:=lt_or_ge x2 2
        ·obtain h128|h128:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,g2,h128,h84]
         ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f32,f4_1,f6_1,f9,f97,h127,h128]
        ·linarith only[f11,f17,h127]
       ·linarith only[bad,f10,f13,f16,f17,f19_1,f42,f4_1,f6_1,f9,f97]
       ·linarith only[bad,f10,f13,f17,f19_1,f3_1,f42,f4_1,f6_1,f9,f97,h84]
      ·obtain h129|h129:=lt_or_ge x3 2
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f4_1,f9,h84]
        ·obtain h130|h130:=lt_or_ge x1 3
         ·obtain h131|h131:=lt_or_ge x4 2
          ·linarith only[f20,f20_1,f21,f32_1,f6,f97,h131]
          ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f4_1,f6_1,f9,g2_1,h130,h131]
         ·obtain h132|h132:=lt_or_ge t 4
          ·linarith only[f20_1,f21,f31_1,f6,f97,g2,h129,h130,h132]
          ·obtain h133|h133:=lt_or_ge x5 3
           ·linarith only[bad,f10,f16,f20_1,f21,f33_1,f3_1,f6_1,f9,f97,h130,h132,h133]
           ·obtain h134|h134:=lt_or_ge x6 2
            ·linarith only[f43,h133,h134]
            ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f33,f35,f4_1,f6_1,f9,f97,h129,h134]
       ·obtain h135|h135:=lt_or_ge x5 4
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f31,f4_1,f9,h129]
         ·linarith only[bad,f10,f13,f15,f19_1,f20,f31,f33_1,f4_1,f6,f9,h129,h135]
        ·obtain h136|h136:=lt_or_ge x1 4
         ·obtain h137|h137:=lt_or_ge t 4
          ·linarith only[bad,f10,f13,f15,f19_1,f21,f33,f4_1,f6,f9,h135,h137]
          ·linarith only[bad,f10,f15,f19_1,f21,f3,f31,f4_1,f6_1,f9,h129,h136,h137]
         ·obtain h138|h138:=lt_or_ge t 5
          ·obtain h139|h139:=lt_or_ge ρ (-1)
           ·linarith only[bad,f10,f13,f15,f19,f21,f3_1,f6,f9,h136,h138,h139]
           ·linarith only[bad,f10,f13,f15,f19_1,f31,f3_1,f6,f9,h129,h136,h138,h139]
          ·obtain h140|h140:=lt_or_ge x1 5
           ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h138,h140]
           ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h140]
      ·linarith only[f19,f97]
      ·linarith only[f19_1,f97]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h141|h141:=lt_or_ge x6 0
      ·linarith only[f13,f19,f26,f35_1,f42,f43,f6,f7,h141]
      ·obtain h142|h142:=lt_or_ge ρ 0
       ·linarith only[bad,f10,f13,f15,f20_1,f21,f43,f4_1,f9,h142]
       ·linarith only[bad,f10,f13,f15,f20_1,f43,f5,f6_1,f9,g7,h141,h142]
     ·linarith only[f20,f43]
    ·linarith only[f13,f19,f43,f6,f7]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·obtain h143|h143:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f15,f20_1,f21,f43,f4_1,f8,f9,h143]
      ·linarith only[bad,f10,f13,f15,f20,f20_1,f5,f7,f9,h143]
     ·linarith only[f20,f26,f43,f7]
    ·linarith only[f19,f26,f43,f7,f8]
    ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
     ·linarith only[f13,f20_1,f43,f6,f7,f8]
     ·linarith only[f13,f19_1,f20,f43,f6,f7]
    ·linarith only[f13,f19,f26,f43,f6,f7,f8]
    ·obtain h144|h144:=lt_or_ge x1 1
     ·obtain h145|h145:=lt_or_ge x6 0
      ·linarith only[f35_1,f43,h145]
      ·obtain h146|h146:=lt_or_ge t 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·obtain h147|h147:=lt_or_ge ρ 0
         ·linarith only[f19,f21,f6,f8,h146,h147]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f43,f5,f6_1,f9,h147]
        ·obtain h148|h148:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,h148]
         ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f43,f5,f6,f9,h146,h148]
       ·obtain h149|h149:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f26,f31_1,f33,f43,f4_1,f6_1,f9,g2_1,h144,h149]
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f15,f20,f20_1,f26,f3,f4_1,f6_1,f9,h144,h146]
         ·obtain h150|h150:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,h150]
          ·linarith only[bad,f10,f11,f16,f19_1,f31,f4_1,f6_1,f9,g2_1,h144,h146,h149,h150]
     ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
      ·obtain h151|h151:=lt_or_ge x2 1
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f4_1,f9,h144]
        ·linarith only[f11_1,f20,h151]
       ·linarith only[f11,f97,h151]
      ·obtain h152|h152:=lt_or_ge x2 2
       ·linarith only[f11_1,f97,h152]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f11,f17,h152]
        ·obtain h153|h153:=lt_or_ge x2 3
         ·linarith only[f11_1,f17,h153]
         ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f33,f43,f4_1,f6_1,f9,h153]
        ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f33,f43,f4_1,f6_1,f9,h152]
      ·obtain h154|h154:=lt_or_ge x3 0
       ·linarith only[f31_1,f33,f43,f97,h154]
       ·obtain h155|h155:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h144,h155]
        ·linarith only[f32,f97,h155]
      ·obtain h156|h156:=lt_or_ge x1 3
       ·obtain h157|h157:=lt_or_ge x4 2
        ·linarith only[f32_1,f97,h157]
        ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h156,h157]
       ·obtain h158|h158:=lt_or_ge x3 2
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,f26,f31_1,g2,h156,h158]
         ·obtain h159|h159:=lt_or_ge x4 2
          ·linarith only[f32_1,f97,h159]
          ·obtain f17|f17|f17:=f17
           ·obtain h160|h160:=lt_or_ge x2 2
            ·linarith only[bad,f10,f11_1,f15,f20_1,f21,f31_1,f32,f3_1,f6_1,f9,h156,h158,h159,h160]
            ·linarith only[f11,f17,h160]
           ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f32,f4_1,f6_1,f9,h159]
           ·linarith only[bad,f10,f13,f17,f19_1,f21,f31_1,f32,f4_1,f6_1,f9,h158,h159]
        ·obtain h161|h161:=lt_or_ge x6 2
         ·linarith only[f31,f35_1,f42,f97,h158,h161]
         ·obtain h162|h162:=lt_or_ge x1 4
          ·obtain h163|h163:=lt_or_ge t 4
           ·linarith only[bad,f10,f13,f15,f19_1,f21,f33,f35,f3_1,f6,f9,h156,h161,h163]
           ·linarith only[bad,f10,f15,f19_1,f21,f31,f3_1,f6_1,f9,g2_1,h158,h162,h163]
          ·obtain h164|h164:=lt_or_ge t 5
           ·obtain h165|h165:=lt_or_ge ρ (-1)
            ·linarith only[bad,f10,f13,f15,f19,f21,f3_1,f6,f9,h162,h164,h165]
            ·linarith only[bad,f10,f13,f16,f19_1,f31,f3_1,f4,f9,h158,h162,h165]
           ·obtain h166|h166:=lt_or_ge x1 5
            ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h164,h166]
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h166]
      ·obtain h167|h167:=lt_or_ge x3 0
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[f19,f20,f26,f31_1,g2,h144,h167]
        ·obtain h168|h168:=lt_or_ge x6 0
         ·linarith only[f35_1,f43,h168]
         ·obtain h169|h169:=lt_or_ge xC 1
          ·linarith only[f16,f20_1,f26,f31_1,g2,h144,h167,h169]
          ·linarith only[bad,f10,f20_1,f26,f31_1,f33,f35,f3_1,f6_1,f9,f97,h144,h167,h168,h169]
       ·obtain h170|h170:=lt_or_ge x4 1
        ·linarith only[f13,f19,f32_1,f6,g2,h144,h170]
        ·linarith only[bad,f10,f15,f21,f26,f31,f32,f3_1,f6_1,f9,f97,h144,h167,h170]
      ·obtain h171|h171:=lt_or_ge x1 2
       ·linarith only[f19_1,f97,g2_1,h171]
       ·obtain h172|h172:=lt_or_ge t 3
        ·obtain h173|h173:=lt_or_ge ρ 0
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f6,f9,h171,h172]
          ·linarith only[f20,f20_1,f21,f6,h172,h173]
         ·obtain h174|h174:=lt_or_ge x2 2
          ·obtain h175|h175:=lt_or_ge x3 1
           ·linarith only[f11_1,f31_1,f97,h173,h174,h175]
           ·obtain h176|h176:=lt_or_ge x6 1
            ·linarith only[f13,f31,f35_1,f42,f6,f97,h175,h176]
            ·obtain h177|h177:=lt_or_ge τ 2
             ·linarith only[bad,f10,f13,f15,f19_1,f3_1,f9,f97,h171,h173,h177]
             ·linarith only[bad,f10,f13,f15,f19_1,f31,f3_1,f6,f9,h171,h172,h175,h177]
          ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f3_1,f43,f6,f9,h171,h172,h174]
        ·obtain h178|h178:=lt_or_ge x1 3
         ·obtain h179|h179:=lt_or_ge x4 2
          ·linarith only[f32_1,h172,h179]
          ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f3_1,f6_1,f9,g2_1,h178,h179]
         ·obtain h180|h180:=lt_or_ge x3 2
          ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[f19,f20,f26,f31_1,g2,h178,h180]
           ·obtain h181|h181:=lt_or_ge x4 2
            ·linarith only[f32_1,h172,h181]
            ·obtain f17|f17|f17:=f17
             ·obtain h182|h182:=lt_or_ge x2 2
              ·linarith only[bad,f10,f11_1,f15,f20_1,f21,f31_1,f32,f3_1,f6_1,f9,h178,h180,h181,h182]
              ·linarith only[f11,f17,h182]
             ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f32,f4_1,f6_1,f9,h181]
             ·linarith only[bad,f10,f13,f17,f19_1,f21,f31_1,f32,f4_1,f6_1,f9,h180,h181]
          ·obtain h183|h183:=lt_or_ge x6 2
           ·linarith only[f31,f35_1,f42,h172,h180,h183]
           ·obtain h184|h184:=lt_or_ge x1 4
            ·obtain h185|h185:=lt_or_ge t 4
             ·linarith only[bad,f10,f13,f15,f19_1,f21,f33,f35,f3_1,f6,f9,h178,h183,h185]
             ·linarith only[bad,f10,f15,f19_1,f21,f31,f3_1,f6_1,f9,g2_1,h180,h184,h185]
            ·obtain h186|h186:=lt_or_ge t 5
             ·obtain h187|h187:=lt_or_ge ρ (-1)
              ·linarith only[bad,f10,f13,f15,f19,f21,f3_1,f6,f9,h184,h186,h187]
              ·linarith only[bad,f10,f13,f16,f19_1,f31,f3_1,f4,f9,h180,h184,h187]
             ·obtain h188|h188:=lt_or_ge x1 5
              ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h186,h188]
              ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h188]
      ·obtain f17|f17|f17:=f17
       ·obtain h189|h189:=lt_or_ge x2 2
        ·obtain h190|h190:=lt_or_ge x4 1
         ·linarith only[f13,f19,f32_1,f6,g2,h144,h190]
         ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f32,f4_1,f6_1,f9,f97,h189,h190]
        ·linarith only[f11,f17,h189]
       ·linarith only[bad,f10,f13,f16,f17,f19_1,f33,f43,f4_1,f6_1,f9,f97]
       ·linarith only[bad,f10,f13,f17,f19_1,f33,f3_1,f43,f4_1,f6_1,f9,f97,h144]
      ·obtain h191|h191:=lt_or_ge x3 2
       ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f4_1,f9,f97]
        ·obtain h192|h192:=lt_or_ge x1 3
         ·obtain h193|h193:=lt_or_ge x4 2
          ·linarith only[f20,f20_1,f21,f32_1,f6,f97,h193]
          ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f4_1,f6_1,f9,g2_1,h192,h193]
         ·obtain h194|h194:=lt_or_ge t 4
          ·linarith only[f20_1,f21,f31_1,f6,f97,g2,h191,h192,h194]
          ·obtain h195|h195:=lt_or_ge xC 1
           ·linarith only[bad,f10,f16,f20_1,f21,f31_1,f3_1,f6_1,f9,h191,h192,h194,h195]
           ·linarith only[bad,f10,f16,f20_1,f21,f31_1,f4_1,f9,f97,h191,h195]
       ·obtain h196|h196:=lt_or_ge x6 2
        ·linarith only[bad,f10,f13,f15,f19_1,f31,f35_1,f42,f4_1,f6,f9,g8,gC,h191,h196]
        ·obtain h197|h197:=lt_or_ge x1 4
         ·obtain h198|h198:=lt_or_ge t 4
          ·linarith only[bad,f10,f13,f15,f19_1,f21,f33,f35,f4_1,f6,f9,h196,h198]
          ·linarith only[bad,f10,f15,f19_1,f21,f3,f31,f4_1,f6_1,f9,h191,h197,h198]
         ·obtain h199|h199:=lt_or_ge t 5
          ·obtain h200|h200:=lt_or_ge ρ (-1)
           ·linarith only[bad,f10,f13,f15,f19,f21,f3_1,f6,f9,h197,h199,h200]
           ·linarith only[bad,f10,f13,f15,f19_1,f31,f3_1,f6,f9,h191,h197,h199,h200]
          ·obtain h201|h201:=lt_or_ge x1 5
           ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h199,h201]
           ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h201]
      ·linarith only[f19,f97]
      ·linarith only[f19_1,f97]
    ·obtain h202|h202:=lt_or_ge t 1
     ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·obtain h203|h203:=lt_or_ge ρ 0
       ·linarith only[f19,f21,f6,f8,h202,h203]
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f4,f5,f9,h203]
      ·obtain h204|h204:=lt_or_ge ρ 1
       ·linarith only[f13,f20,f20_1,f26,f6,h202,h204]
       ·obtain f17|f17|f17:=f17
        ·obtain h205|h205:=lt_or_ge x2 2
         ·obtain h206|h206:=lt_or_ge x6 0
          ·linarith only[f11_1,f13,f20_1,f42,f43,f6,f7,h204,h205,h206]
          ·obtain h207|h207:=lt_or_ge x2 1
           ·linarith only[f11_1,f20,h207]
           ·linarith only[bad,f10,f13,f15,f19_1,f33,f35,f5,f6,f9,g3,h202,h206,h207]
         ·linarith only[f11,f17,h205]
        ·obtain h208|h208:=lt_or_ge x2 3
         ·linarith only[f11_1,f17,h208]
         ·obtain h209|h209:=lt_or_ge x3 (-4)
          ·obtain h210|h210:=lt_or_ge x6 (-2)
           ·obtain f18|f18|f18:=f18
            ·linarith only[f13,f18,f20_1,f26,f42,f43,f6,f7,h210]
            ·linarith only[bad,f10,f13,f16,f18,f20_1,f26,f5,f6,f9,h202]
            ·linarith only[bad,f10,f13,f18,f20_1,f26,f42,f43,f5,f6,f9,h202,h210]
           ·linarith only[f31_1,g7,h202,h209,h210]
          ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f5,f6,f9,h202,h208,h209]
        ·linarith only[bad,f10,f13,f17,f19_1,f26,f5,f6,f9,h202,h204]
     ·obtain h211|h211:=lt_or_ge x1 1
      ·obtain h212|h212:=lt_or_ge x4 1
       ·linarith only[f32_1,h202,h212]
       ·linarith only[bad,f10,f15,f16,f19_1,f26,f3,f32,f4_1,f6_1,f9,h211,h212]
      ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
       ·obtain h213|h213:=lt_or_ge x2 1
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f4_1,f9,h211]
         ·linarith only[f11_1,f20,h213]
        ·linarith only[f11,f97,h213]
       ·obtain h214|h214:=lt_or_ge x2 2
        ·linarith only[f11_1,f97,h214]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f11,f17,h214]
         ·obtain h215|h215:=lt_or_ge x2 3
          ·linarith only[f11_1,f17,h215]
          ·obtain h216|h216:=lt_or_ge t 2
           ·obtain h217|h217:=lt_or_ge x4 1
            ·linarith only[f32_1,h202,h217]
            ·linarith only[f32,h216,h217]
           ·obtain h218|h218:=lt_or_ge x1 2
            ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h215,h216,h218]
            ·obtain h219|h219:=lt_or_ge x3 (-2)
             ·linarith only[bad,f10,f11,f13,f16,f21,f31_1,f3_1,f4_1,f9,h215,h218,h219]
             ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f31,f4_1,f9,h215,h219]
         ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f3_1,f4_1,f9,h211,h214]
       ·obtain h220|h220:=lt_or_ge x3 0
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,f26,f31_1,g2,h211,h220]
         ·obtain h221|h221:=lt_or_ge x4 1
          ·linarith only[f32_1,h202,h221]
          ·linarith only[f32,f97,h221]
        ·obtain h222|h222:=lt_or_ge x4 1
         ·linarith only[f32_1,h202,h222]
         ·linarith only[f32,f97,h222]
       ·obtain h223|h223:=lt_or_ge x1 3
        ·obtain h224|h224:=lt_or_ge x4 2
         ·linarith only[f32_1,f97,h224]
         ·linarith only[bad,f10,f15,f16,f19_1,f21,f3,f32,f4_1,f6_1,f9,h223,h224]
        ·obtain h225|h225:=lt_or_ge x3 2
         ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
          ·linarith only[f19,f20,f26,f31_1,g2,h223,h225]
          ·obtain h226|h226:=lt_or_ge x4 2
           ·linarith only[f32_1,f97,h226]
           ·obtain f17|f17|f17:=f17
            ·obtain h227|h227:=lt_or_ge x2 2
             ·linarith only[bad,f10,f11_1,f15,f20_1,f21,f31_1,f32,f3_1,f6_1,f9,h223,h225,h226,h227]
             ·linarith only[f11,f17,h227]
            ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f32,f4_1,f6_1,f9,h226]
            ·linarith only[bad,f10,f13,f17,f19_1,f21,f31_1,f32,f4_1,f6_1,f9,h225,h226]
         ·obtain h228|h228:=lt_or_ge x1 4
          ·obtain h229|h229:=lt_or_ge t 4
           ·linarith only[bad,f10,f13,f15,f19_1,f21,f31,f3_1,f6,f9,h223,h225,h229]
           ·linarith only[bad,f10,f15,f19_1,f21,f31,f3_1,f6_1,f9,g2_1,h225,h228,h229]
          ·obtain h230|h230:=lt_or_ge t 5
           ·obtain h231|h231:=lt_or_ge ρ (-1)
            ·linarith only[bad,f10,f13,f15,f19,f21,f3_1,f6,f9,h228,h230,h231]
            ·linarith only[bad,f10,f13,f16,f19_1,f31,f3_1,f4,f9,h225,h228,h231]
           ·obtain h232|h232:=lt_or_ge x1 5
            ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h230,h232]
            ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h232]
       ·obtain h233|h233:=lt_or_ge x3 0
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[f19,f20,f26,f31_1,g2,h211,h233]
         ·obtain h234|h234:=lt_or_ge x4 1
          ·linarith only[f32_1,h202,h234]
          ·obtain h235|h235:=lt_or_ge xC 1
           ·linarith only[f16,f20_1,f26,f31_1,g2,h211,h233,h235]
           ·obtain h236|h236:=lt_or_ge x2 2
            ·linarith only[f11_1,f20_1,f26,f31_1,g2,h211,h233,h236]
            ·linarith only[bad,f10,f11,f16,f20_1,f26,f32,f3_1,f6_1,f9,f97,h211,h234,h236]
        ·obtain h237|h237:=lt_or_ge x4 1
         ·linarith only[f32_1,h202,h237]
         ·linarith only[bad,f10,f15,f21,f26,f31,f32,f3_1,f6_1,f9,f97,h211,h233,h237]
       ·obtain h238|h238:=lt_or_ge x1 2
        ·linarith only[f19_1,f97,g2_1,h238]
        ·obtain h239|h239:=lt_or_ge t 3
         ·obtain h240|h240:=lt_or_ge ρ 0
          ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f6,f9,h238,h239]
           ·linarith only[f20,f20_1,f21,f6,h239,h240]
          ·obtain h241|h241:=lt_or_ge x2 2
           ·obtain h242|h242:=lt_or_ge x3 1
            ·linarith only[f11_1,f31_1,f97,h240,h241,h242]
            ·obtain h243|h243:=lt_or_ge τ 2
             ·linarith only[bad,f10,f13,f15,f19_1,f3_1,f9,f97,h238,h240,h243]
             ·linarith only[bad,f10,f13,f15,f19_1,f31,f3_1,f6,f9,h238,h239,h242,h243]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,h241]
            ·obtain h244|h244:=lt_or_ge x2 3
             ·linarith only[f11_1,f17,h244]
             ·linarith only[bad,f10,f11,f13,f16,f21,f3_1,f4,f6,f9,h238,h239,h244]
            ·linarith only[bad,f10,f11,f13,f17,f19_1,f21,f3_1,f6,f9,h238,h239,h241]
         ·obtain h245|h245:=lt_or_ge x1 3
          ·obtain h246|h246:=lt_or_ge x4 2
           ·linarith only[f32_1,h239,h246]
           ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f3_1,f6_1,f9,g2_1,h245,h246]
          ·obtain h247|h247:=lt_or_ge x3 2
           ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
            ·linarith only[f19,f20,f26,f31_1,g2,h245,h247]
            ·obtain h248|h248:=lt_or_ge x4 2
             ·linarith only[f32_1,h239,h248]
             ·obtain f17|f17|f17:=f17
              ·obtain h249|h249:=lt_or_ge x2 2
               ·linarith only[bad,f10,f11_1,f15,f20_1,f21,f31_1,f32,f3_1,f6_1,f9,h245,h247,h248,h249]
               ·linarith only[f11,f17,h249]
              ·linarith only[bad,f10,f13,f16,f17,f19_1,f21,f32,f4_1,f6_1,f9,h248]
              ·linarith only[bad,f10,f13,f17,f19_1,f21,f31_1,f32,f4_1,f6_1,f9,h247,h248]
           ·obtain h250|h250:=lt_or_ge x1 4
            ·obtain h251|h251:=lt_or_ge t 4
             ·linarith only[bad,f10,f13,f15,f19_1,f21,f31,f3_1,f6,f9,h245,h247,h251]
             ·linarith only[bad,f10,f15,f19_1,f21,f31,f3_1,f6_1,f9,g2_1,h247,h250,h251]
            ·obtain h252|h252:=lt_or_ge t 5
             ·obtain h253|h253:=lt_or_ge ρ (-1)
              ·linarith only[bad,f10,f13,f15,f19,f21,f3_1,f6,f9,h250,h252,h253]
              ·linarith only[bad,f10,f13,f16,f19_1,f31,f3_1,f4,f9,h247,h250,h253]
             ·obtain h254|h254:=lt_or_ge x1 5
              ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h252,h254]
              ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h254]
       ·obtain f17|f17|f17:=f17
        ·obtain h255|h255:=lt_or_ge x2 2
         ·obtain h256|h256:=lt_or_ge x4 1
          ·linarith only[f32_1,h202,h256]
          ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f32,f4_1,f6_1,f9,f97,h255,h256]
         ·linarith only[f11,f17,h255]
        ·obtain h257|h257:=lt_or_ge x2 3
         ·linarith only[f11_1,f17,h257]
         ·obtain h258|h258:=lt_or_ge t 2
          ·obtain h259|h259:=lt_or_ge x4 1
           ·linarith only[f32_1,h202,h259]
           ·linarith only[f32,h258,h259]
          ·obtain h260|h260:=lt_or_ge x1 2
           ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h257,h258,h260]
           ·obtain h261|h261:=lt_or_ge x3 (-2)
            ·linarith only[bad,f10,f11,f13,f16,f21,f31_1,f3_1,f9,f97,h257,h260,h261]
            ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f4_1,f9,f97,h257,h261]
        ·linarith only[bad,f10,f13,f17,f19_1,f21,f3_1,f4,f9,f97,h211]
       ·obtain h262|h262:=lt_or_ge x3 2
        ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f3_1,f4_1,f9,h211]
         ·obtain h263|h263:=lt_or_ge x1 3
          ·obtain h264|h264:=lt_or_ge x4 2
           ·linarith only[f20,f20_1,f21,f32_1,f6,f97,h264]
           ·linarith only[bad,f10,f15,f16,f19_1,f21,f32,f4_1,f6_1,f9,g2_1,h263,h264]
          ·obtain h265|h265:=lt_or_ge t 4
           ·linarith only[f20_1,f21,f31_1,f6,f97,g2,h262,h263,h265]
           ·obtain h266|h266:=lt_or_ge x6 2
            ·linarith only[bad,f10,f16,f20_1,f21,f3_1,f42,f43,f6,f9,f97,g2,h263,h266]
            ·linarith only[bad,f10,f16,f19_1,f21,f31_1,f33,f35,f4_1,f6_1,f9,f97,h262,h266]
        ·obtain h267|h267:=lt_or_ge x1 4
         ·obtain h268|h268:=lt_or_ge t 4
          ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
           ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f31,f4_1,f9,h262]
           ·linarith only[bad,f10,f13,f15,f19_1,f20,f31,f4_1,f6,f9,h262,h268]
          ·linarith only[bad,f10,f15,f19_1,f21,f3,f31,f4_1,f6_1,f9,h262,h267,h268]
         ·obtain h269|h269:=lt_or_ge t 5
          ·obtain h270|h270:=lt_or_ge ρ (-1)
           ·linarith only[bad,f10,f13,f15,f19,f21,f3_1,f6,f9,h267,h269,h270]
           ·linarith only[bad,f10,f13,f15,f19_1,f31,f3_1,f6,f9,h262,h267,h269,h270]
          ·obtain h271|h271:=lt_or_ge x1 5
           ·linarith only[bad,f10,f15,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h269,h271]
           ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f3_1,f4_1,f9,h271]
       ·linarith only[f19,f97]
       ·linarith only[f19_1,f97]
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain h272|h272:=lt_or_ge x5 0
    ·linarith only[f13,f19,f20,f26,f33_1,f6,f7,h272]
    ·obtain h273|h273:=lt_or_ge x6 0
     ·linarith only[f35_1,h272,h273]
     ·obtain h274|h274:=lt_or_ge x1 1
      ·obtain h275|h275:=lt_or_ge ρ 0
       ·linarith only[f26,f8,g2_1,h274,h275]
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f5,f6_1,f9,h272,h275]
      ·obtain h276|h276:=lt_or_ge x4 1
       ·linarith only[f13,f19,f32_1,f6,g2,h274,h276]
       ·obtain f22|f22:=f22
        ·linarith only[f20,f22]
        ·obtain h277|h277:=lt_or_ge x6 1
         ·linarith only[f19,f20,f21,f32,f6_1,g2,g7_1,h274,h276,h277]
         ·obtain h278|h278:=lt_or_ge x3 2
          ·linarith only[bad,f10,f15,f19,f20,f21,f31_1,f4_1,f6_1,f9,g7,h277,h278]
          ·obtain h279|h279:=lt_or_ge x4 2
           ·linarith only[bad,f10,f114_1,f13,f15,f20_1,f31,f4_1,f6,f8,f9,h278,h279]
           ·obtain h280|h280:=lt_or_ge x6 2
            ·linarith only[f31,f32,g7_1,h278,h279,h280]
            ·obtain h281|h281:=lt_or_ge x3 3
             ·linarith only[bad,f10,f15,f19,f20,f21,f31_1,f33,f35,f4_1,f6_1,f9,h280,h281]
             ·obtain h282|h282:=lt_or_ge x1 5
              ·linarith only[bad,f10,f13,f15,f20_1,f3,f31,f4_1,f8,f9,h281,h282]
              ·obtain h283|h283:=lt_or_ge x4 3
               ·linarith only[f13,f19,f32_1,f6,g2,h282,h283]
               ·obtain h284|h284:=lt_or_ge x5 7
                ·linarith only[bad,f10,f15,f19,f20,f21,f32,f33_1,f4_1,f6_1,f9,h283,h284]
                ·obtain h285|h285:=lt_or_ge ρ (-5)
                 ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f4_1,f9,h285]
                 ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f4_1,f6_1,f9,h284,h285]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·linarith only[f20,f43]
    ·linarith only[f13,f20_1,f43,f6,f7]
    ·linarith only[f13,f20,f21,f43,f7]
    ·linarith only[f13,f20,f20_1,f21,f43,f7]
    ·linarith only[f13,f19_1,f20,f43,f6,f7]
    ·linarith only[f13,f20,f20_1,f21,f43,f6,f7]
    ·obtain h286|h286:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h286]
     ·obtain h287|h287:=lt_or_ge x6 0
      ·linarith only[f35_1,f43,h287]
      ·obtain h288|h288:=lt_or_ge t 1
       ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f43,f5,f6,f9,h286,h288]
       ·obtain h289|h289:=lt_or_ge x1 1
        ·linarith only[bad,f10,f11,f16,f19_1,f21,f4_1,f6_1,f9,g2_1,h286,h288,h289]
        ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
         ·linarith only[f11,f97,h286]
         ·linarith only[bad,f10,f13,f16,f19_1,f21,f3_1,f4_1,f9,f97,h289]
         ·obtain h290|h290:=lt_or_ge x4 1
          ·linarith only[f32_1,h288,h290]
          ·linarith only[f32,f97,h290]
         ·obtain h291|h291:=lt_or_ge x1 3
          ·linarith only[bad,f10,f11,f16,f19_1,f21,f4_1,f6_1,f9,f97,g2_1,h286,h291]
          ·obtain h292|h292:=lt_or_ge t 4
           ·obtain h293|h293:=lt_or_ge x4 2
            ·linarith only[f32_1,f97,h293]
            ·linarith only[f32,h292,h293]
           ·obtain h294|h294:=lt_or_ge x1 4
            ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h286,h292,h294]
            ·obtain h295|h295:=lt_or_ge t 5
             ·obtain h296|h296:=lt_or_ge x5 4
              ·linarith only[bad,f10,f13,f16,f20_1,f21,f33_1,f3_1,f4,f9,h292,h294,h296]
              ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f33,f3_1,f9,h286,h294,h295,h296]
             ·obtain h297|h297:=lt_or_ge x1 5
              ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h286,h295,h297]
              ·obtain h298|h298:=lt_or_ge t 6
               ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h286,h297,h298]
               ·obtain h299|h299:=lt_or_ge x1 6
                ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h286,h298,h299]
                ·obtain h300|h300:=lt_or_ge t 7
                 ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h286,h299,h300]
                 ·obtain h301|h301:=lt_or_ge x1 7
                  ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h286,h300,h301]
                  ·obtain h302|h302:=lt_or_ge t 8
                   ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h286,h301,h302]
                   ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h286,h302]
         ·obtain h303|h303:=lt_or_ge x4 1
          ·linarith only[f32_1,h288,h303]
          ·linarith only[bad,f10,f11,f16,f20_1,f21,f32,f3_1,f6_1,f9,f97,h286,h289,h303]
         ·obtain h304|h304:=lt_or_ge x1 2
          ·linarith only[f19_1,f97,g2_1,h304]
          ·obtain h305|h305:=lt_or_ge t 3
           ·obtain h306|h306:=lt_or_ge x3 1
            ·linarith only[bad,f10,f13,f16,f20_1,f21,f31_1,f9,f97,g1,h304,h306]
            ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f6,f9,g1,h286,h304,h305,h306]
           ·obtain h307|h307:=lt_or_ge x1 3
            ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h286,h305,h307]
            ·obtain h308|h308:=lt_or_ge t 4
             ·obtain h309|h309:=lt_or_ge x4 2
              ·linarith only[f32_1,h305,h309]
              ·linarith only[f32,h308,h309]
             ·obtain h310|h310:=lt_or_ge x1 4
              ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h286,h308,h310]
              ·obtain h311|h311:=lt_or_ge t 5
               ·obtain h312|h312:=lt_or_ge x5 4
                ·linarith only[bad,f10,f13,f16,f20_1,f21,f33_1,f3_1,f4,f9,h308,h310,h312]
                ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f33,f3_1,f9,h286,h310,h311,h312]
               ·obtain h313|h313:=lt_or_ge x1 5
                ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h286,h311,h313]
                ·obtain h314|h314:=lt_or_ge t 6
                 ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h286,h313,h314]
                 ·obtain h315|h315:=lt_or_ge x1 6
                  ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h286,h314,h315]
                  ·obtain h316|h316:=lt_or_ge t 7
                   ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h286,h315,h316]
                   ·obtain h317|h317:=lt_or_ge x1 7
                    ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h286,h316,h317]
                    ·obtain h318|h318:=lt_or_ge t 8
                     ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h286,h317,h318]
                     ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h286,h318]
         ·obtain h319|h319:=lt_or_ge x4 1
          ·linarith only[f32_1,h288,h319]
          ·linarith only[bad,f10,f13,f16,f19_1,f21,f32,f4_1,f6_1,f9,f97,h319]
         ·obtain h320|h320:=lt_or_ge x1 4
          ·linarith only[f11,f13,f21,f97,g2_1,h286,h320]
          ·obtain h321|h321:=lt_or_ge t 5
           ·obtain h322|h322:=lt_or_ge x5 4
            ·linarith only[f13,f20_1,f21,f33_1,f6,f97,g2,h320,h322]
            ·linarith only[bad,f10,f111,f13,f15,f19_1,f33,f9,g1,g3,h286,h320,h321,h322]
           ·obtain h323|h323:=lt_or_ge x1 5
            ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h286,h321,h323]
            ·obtain h324|h324:=lt_or_ge t 6
             ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h286,h323,h324]
             ·obtain h325|h325:=lt_or_ge x1 6
              ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h286,h324,h325]
              ·obtain h326|h326:=lt_or_ge t 7
               ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h286,h325,h326]
               ·obtain h327|h327:=lt_or_ge x1 7
                ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h286,h326,h327]
                ·obtain h328|h328:=lt_or_ge t 8
                 ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h286,h327,h328]
                 ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h286,h328]
         ·linarith only[f20_1,f97]
         ·linarith only[f19_1,f97]
    ·obtain h329|h329:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h329]
     ·obtain f42|f42|f42|f42|f42|f42|f42|f42:=f42
      ·linarith only[f20,f42]
      ·linarith only[f13,f20_1,f42,f6,f7]
      ·linarith only[f13,f20,f21,f42,f7]
      ·linarith only[f13,f20,f20_1,f21,f42,f7]
      ·linarith only[f13,f19_1,f20,f42,f6,f7]
      ·linarith only[f13,f20,f20_1,f21,f42,f6,f7]
      ·obtain h330|h330:=lt_or_ge x5 0
       ·linarith only[f33_1,f42,h330]
       ·obtain h331|h331:=lt_or_ge t 1
        ·linarith only[bad,f10,f11,f13,f16,f19_1,f42,f5,f6,f9,h329,h331]
        ·obtain h332|h332:=lt_or_ge x1 1
         ·linarith only[bad,f10,f11,f16,f19_1,f21,f3,f4_1,f6_1,f9,h329,h331,h332]
         ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
          ·linarith only[f11,f97,h329]
          ·linarith only[bad,f10,f13,f16,f19_1,f21,f3_1,f4_1,f9,f97,h332]
          ·obtain h333|h333:=lt_or_ge x4 1
           ·linarith only[f32_1,h331,h333]
           ·linarith only[f32,f97,h333]
          ·obtain h334|h334:=lt_or_ge x1 3
           ·linarith only[bad,f10,f11,f16,f19_1,f21,f4_1,f6_1,f9,f97,g2_1,h329,h334]
           ·obtain h335|h335:=lt_or_ge t 4
            ·obtain h336|h336:=lt_or_ge x4 2
             ·linarith only[f32_1,f97,h336]
             ·linarith only[f32,h335,h336]
            ·obtain h337|h337:=lt_or_ge x1 4
             ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h335,h337]
             ·obtain h338|h338:=lt_or_ge t 5
              ·obtain h339|h339:=lt_or_ge x5 4
               ·linarith only[bad,f10,f13,f16,f20_1,f21,f33_1,f3_1,f4,f9,h335,h337,h339]
               ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f33,f3_1,f9,h329,h337,h338,h339]
              ·obtain h340|h340:=lt_or_ge x1 5
               ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h338,h340]
               ·obtain h341|h341:=lt_or_ge t 6
                ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h340,h341]
                ·obtain h342|h342:=lt_or_ge x1 6
                 ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h341,h342]
                 ·obtain h343|h343:=lt_or_ge t 7
                  ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h342,h343]
                  ·obtain h344|h344:=lt_or_ge x1 7
                   ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h343,h344]
                   ·obtain h345|h345:=lt_or_ge t 8
                    ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h344,h345]
                    ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h329,h345]
          ·obtain h346|h346:=lt_or_ge x4 1
           ·linarith only[f32_1,h331,h346]
           ·linarith only[bad,f10,f11,f16,f20_1,f21,f32,f3_1,f6_1,f9,f97,h329,h332,h346]
          ·obtain h347|h347:=lt_or_ge x1 2
           ·linarith only[f19_1,f97,g2_1,h347]
           ·obtain h348|h348:=lt_or_ge t 3
            ·obtain h349|h349:=lt_or_ge x6 1
             ·linarith only[bad,f10,f13,f16,f20_1,f21,f33_1,f43,f6,f9,f97,g1,h347,h349]
             ·linarith only[bad,f10,f11,f13,f16,f19_1,f33,f35,f6,f9,g1,h329,h347,h348,h349]
            ·obtain h350|h350:=lt_or_ge x1 3
             ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h348,h350]
             ·obtain h351|h351:=lt_or_ge t 4
              ·obtain h352|h352:=lt_or_ge x4 2
               ·linarith only[f32_1,h348,h352]
               ·linarith only[f32,h351,h352]
              ·obtain h353|h353:=lt_or_ge x1 4
               ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h351,h353]
               ·obtain h354|h354:=lt_or_ge t 5
                ·obtain h355|h355:=lt_or_ge x5 4
                 ·linarith only[bad,f10,f13,f16,f20_1,f21,f33_1,f3_1,f4,f9,h351,h353,h355]
                 ·linarith only[bad,f10,f11,f111,f13,f16,f19_1,f33,f3_1,f9,h329,h353,h354,h355]
                ·obtain h356|h356:=lt_or_ge x1 5
                 ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h354,h356]
                 ·obtain h357|h357:=lt_or_ge t 6
                  ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h356,h357]
                  ·obtain h358|h358:=lt_or_ge x1 6
                   ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h357,h358]
                   ·obtain h359|h359:=lt_or_ge t 7
                    ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h358,h359]
                    ·obtain h360|h360:=lt_or_ge x1 7
                     ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h359,h360]
                     ·obtain h361|h361:=lt_or_ge t 8
                      ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h360,h361]
                      ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h329,h361]
          ·obtain h362|h362:=lt_or_ge x4 1
           ·linarith only[f32_1,h331,h362]
           ·linarith only[bad,f10,f13,f16,f19_1,f21,f32,f4_1,f6_1,f9,f97,h362]
          ·obtain h363|h363:=lt_or_ge x6 2
           ·linarith only[f11,f13,f20_1,f21,f33_1,f43,f6,f97,h329,h363]
           ·obtain h364|h364:=lt_or_ge x1 4
            ·linarith only[f11,f19_1,f21,f6_1,f97,g2_1,g7,h329,h363,h364]
            ·obtain h365|h365:=lt_or_ge t 5
             ·linarith only[bad,f10,f111,f13,f15,f19_1,f9,g1,g3,g7,h329,h363,h364,h365]
             ·obtain h366|h366:=lt_or_ge x1 5
              ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h365,h366]
              ·obtain h367|h367:=lt_or_ge t 6
               ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h366,h367]
               ·obtain h368|h368:=lt_or_ge x1 6
                ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h367,h368]
                ·obtain h369|h369:=lt_or_ge t 7
                 ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h368,h369]
                 ·obtain h370|h370:=lt_or_ge x1 7
                  ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h369,h370]
                  ·obtain h371|h371:=lt_or_ge t 8
                   ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h370,h371]
                   ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h329,h371]
          ·linarith only[f20_1,f97]
          ·linarith only[f19_1,f97]
      ·obtain h372|h372:=lt_or_ge t 1
       ·obtain h373|h373:=lt_or_ge x3 0
        ·linarith only[bad,f10,f13,f16,f20_1,f21,f31_1,f5,f7,f9,h373]
        ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f5,f6,f9,h329,h372,h373]
       ·obtain h374|h374:=lt_or_ge x1 1
        ·linarith only[bad,f10,f11,f16,f19_1,f21,f4_1,f6_1,f9,g2_1,h329,h372,h374]
        ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
         ·linarith only[f11,f97,h329]
         ·linarith only[bad,f10,f13,f16,f19_1,f21,f3_1,f4_1,f9,f97,h374]
         ·obtain h375|h375:=lt_or_ge x4 1
          ·linarith only[f32_1,h372,h375]
          ·linarith only[f32,f97,h375]
         ·obtain h376|h376:=lt_or_ge x1 3
          ·linarith only[bad,f10,f11,f16,f19_1,f21,f4_1,f6_1,f9,f97,g2_1,h329,h376]
          ·obtain h377|h377:=lt_or_ge t 4
           ·obtain h378|h378:=lt_or_ge x4 2
            ·linarith only[f32_1,f97,h378]
            ·linarith only[f32,h377,h378]
           ·obtain h379|h379:=lt_or_ge x1 4
            ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h377,h379]
            ·obtain h380|h380:=lt_or_ge t 5
             ·obtain h381|h381:=lt_or_ge ρ (-1)
              ·linarith only[f11,f13,f20_1,f21,f6,h329,h380,h381]
              ·obtain h382|h382:=lt_or_ge x3 2
               ·linarith only[bad,f10,f13,f16,f20_1,f21,f31_1,f3_1,f4,f9,h379,h382]
               ·linarith only[bad,f10,f13,f16,f19_1,f31,f3_1,f4,f9,h379,h381,h382]
             ·obtain h383|h383:=lt_or_ge x1 5
              ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h380,h383]
              ·obtain h384|h384:=lt_or_ge t 6
               ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h383,h384]
               ·obtain h385|h385:=lt_or_ge x1 6
                ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h384,h385]
                ·obtain h386|h386:=lt_or_ge t 7
                 ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h385,h386]
                 ·obtain h387|h387:=lt_or_ge x1 7
                  ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h386,h387]
                  ·obtain h388|h388:=lt_or_ge t 8
                   ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h387,h388]
                   ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h329,h388]
         ·obtain h389|h389:=lt_or_ge x4 1
          ·linarith only[f32_1,h372,h389]
          ·linarith only[bad,f10,f11,f16,f20_1,f21,f32,f3_1,f6_1,f9,f97,h329,h374,h389]
         ·obtain h390|h390:=lt_or_ge x1 2
          ·linarith only[f19_1,f97,g2_1,h390]
          ·obtain h391|h391:=lt_or_ge t 3
           ·obtain h392|h392:=lt_or_ge x3 1
            ·linarith only[bad,f10,f13,f16,f20_1,f21,f31_1,f9,f97,g1,h390,h392]
            ·linarith only[bad,f10,f11,f13,f16,f19_1,f31,f6,f9,g1,h329,h390,h391,h392]
           ·obtain h393|h393:=lt_or_ge x1 3
            ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h391,h393]
            ·obtain h394|h394:=lt_or_ge t 4
             ·obtain h395|h395:=lt_or_ge x4 2
              ·linarith only[f32_1,h391,h395]
              ·linarith only[f32,h394,h395]
             ·obtain h396|h396:=lt_or_ge x1 4
              ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h394,h396]
              ·obtain h397|h397:=lt_or_ge t 5
               ·obtain h398|h398:=lt_or_ge ρ (-1)
                ·linarith only[f11,f13,f20_1,f21,f6,h329,h397,h398]
                ·obtain h399|h399:=lt_or_ge x3 2
                 ·linarith only[bad,f10,f13,f16,f20_1,f21,f31_1,f3_1,f4,f9,h396,h399]
                 ·linarith only[bad,f10,f13,f16,f19_1,f31,f3_1,f4,f9,h396,h398,h399]
               ·obtain h400|h400:=lt_or_ge x1 5
                ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h397,h400]
                ·obtain h401|h401:=lt_or_ge t 6
                 ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h400,h401]
                 ·obtain h402|h402:=lt_or_ge x1 6
                  ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h401,h402]
                  ·obtain h403|h403:=lt_or_ge t 7
                   ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h402,h403]
                   ·obtain h404|h404:=lt_or_ge x1 7
                    ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h403,h404]
                    ·obtain h405|h405:=lt_or_ge t 8
                     ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h404,h405]
                     ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h329,h405]
         ·obtain h406|h406:=lt_or_ge x4 1
          ·linarith only[f32_1,h372,h406]
          ·linarith only[bad,f10,f13,f16,f19_1,f21,f32,f4_1,f6_1,f9,f97,h406]
         ·obtain h407|h407:=lt_or_ge x1 4
          ·linarith only[f11,f13,f21,f97,g2_1,h329,h407]
          ·obtain h408|h408:=lt_or_ge t 5
           ·obtain h409|h409:=lt_or_ge ρ (-1)
            ·linarith only[f11,f13,f20_1,f21,f6,h329,h408,h409]
            ·obtain h410|h410:=lt_or_ge x3 2
             ·linarith only[f13,f20_1,f21,f31_1,f97,g2,h407,h410]
             ·linarith only[bad,f10,f111,f13,f15,f19_1,f9,g1,g4,h407,h408,h409,h410]
           ·obtain h411|h411:=lt_or_ge x1 5
            ·linarith only[bad,f10,f11,f15,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h408,h411]
            ·obtain h412|h412:=lt_or_ge t 6
             ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h411,h412]
             ·obtain h413|h413:=lt_or_ge x1 6
              ·linarith only[bad,f10,f11,f15,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h412,h413]
              ·obtain h414|h414:=lt_or_ge t 7
               ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h413,h414]
               ·obtain h415|h415:=lt_or_ge x1 7
                ·linarith only[bad,f10,f11,f16,f19_1,f21,f3_1,f6_1,f9,g2_1,h329,h414,h415]
                ·obtain h416|h416:=lt_or_ge t 8
                 ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f21,f3_1,f9,h329,h415,h416]
                 ·linarith only[bad,f10,f11,f13,f16,f19_1,f21,f4_1,f6_1,f9,h329,h416]
         ·linarith only[f20_1,f97]
         ·linarith only[f19_1,f97]
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·obtain h417|h417:=lt_or_ge x5 0
    ·linarith only[f13,f19,f20,f26,f33_1,f6,f7,h417]
    ·obtain h418|h418:=lt_or_ge x6 0
     ·linarith only[f35_1,h417,h418]
     ·obtain h419|h419:=lt_or_ge x5 1
      ·obtain h420|h420:=lt_or_ge ρ 0
       ·obtain h421|h421:=lt_or_ge a 2
        ·linarith only[f26,f8,h420,h421]
        ·linarith only[f13,f19,f20,f26,f33_1,f6,h419,h421]
       ·linarith only[bad,f10,f13,f15,f20,f20_1,f33,f5,f6_1,f9,h417,h420]
      ·obtain h422|h422:=lt_or_ge x4 1
       ·linarith only[bad,f10,f13,f15,f20_1,f32_1,f33,f5,f6,f8,f9,h419,h422]
       ·obtain h423|h423:=lt_or_ge x3 2
        ·linarith only[bad,f10,f15,f20_1,f21,f31_1,f32,f4_1,f6_1,f8,f9,h422,h423]
        ·linarith only[bad,f10,f13,f15,f20_1,f21,f31,f4_1,f8,f9,h423]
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
   ·obtain h424|h424:=lt_or_ge x4 1
    ·linarith only[f19,f26,f32_1,f6,f7,h424]
    ·linarith only[bad,f10,f14,f15,f16,f19_1,f26,f32,f4_1,f6_1,f9,h424]
theorem bpSdeep1k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  181852*((8*a+20*ρ-8*τ))+2545184*(H)-365911*(y)-2545166*(τ)+3463630*(ucQ76 2 τ)+107903*(i)+426875*(m)-1088896*((a%2))+2909609:=by
 have hL:=bpLdeep1k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep1 s dv info lev)
 linarith only[hL]
theorem bpLdeep1k2 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) (hh:bpHdeep2 H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ) :
 0 ≤ 2545184*H+1454816*a+107903*i+426875*m-1088896*x0-38338*xA+3463630*xC-365911*y+3637040*ρ-3999982*τ:=by
 obtain ⟨_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,_,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f36,f36_1⟩,f97,_,⟨f110,f110_1⟩,⟨f111,_⟩,f112,⟨f113,f113_1⟩,⟨_,f114_1⟩,_,_,_,_,_,_,_,⟨g2,g2_1⟩,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2545184*H-1454816*a-107903*i-426875*m+1088896*x0+38338*xA-3463630*xC+365911*y-3637040*ρ+3999982*τ-1 := by clear * - bad0;omega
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
      ·linarith only[bad,f10,f111,f13,f15,f19,f21,f22,f27,f3_1,f9,h2,h3]
      ·obtain h4|h4:=lt_or_ge x1 2
       ·linarith only[bad,f10,f15,f20_1,f21,f22,f27,f3_1,f6_1,f9,g2_1,h3,h4]
       ·obtain h5|h5:=lt_or_ge t 3
        ·linarith only[bad,f10,f111,f13,f15,f19,f21,f22,f27,f3_1,f9,h4,h5]
        ·obtain h6|h6:=lt_or_ge x1 3
         ·linarith only[bad,f10,f15,f20_1,f21,f22,f27,f3_1,f6_1,f9,g2_1,h5,h6]
         ·linarith only[bad,f10,f13,f15,f20_1,f21,f22,f27,f3_1,f4_1,f9,h6]
  ·linarith only[f20,f21]
 ·obtain h7|h7:=lt_or_ge x2 1
  ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
   ·linarith only[bad,f10,f114_1,f13,f15,f20,f20_1,f21,f27,f5,f6,f9,h7]
   ·linarith only[f13,f20_1,f36_1,f6,f7,h7]
  ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
   ·obtain h8|h8:=lt_or_ge x3 1
    ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f21,f27,f36,f4_1,f6_1,f9,h7,h8]
    ·linarith only[f110,f97,h8]
   ·obtain h9|h9:=lt_or_ge x3 2
    ·linarith only[f110_1,f97,h9]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f110,f17,h9]
     ·obtain h10|h10:=lt_or_ge x3 3
      ·linarith only[f110_1,f17,h10]
      ·linarith only[bad,f10,f110,f13,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h10,h7]
     ·linarith only[bad,f10,f110,f13,f17,f19_1,f21,f27,f36,f4_1,f6_1,f9,h7,h9]
   ·linarith only[f36,f97,h7]
   ·obtain h11|h11:=lt_or_ge x2 2
    ·linarith only[f36_1,f97,h11]
    ·obtain h12|h12:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f27,f4_1,f9,h12]
     ·linarith only[bad,f10,f13,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h11,h12]
   ·obtain h13|h13:=lt_or_ge x1 1
    ·obtain h14|h14:=lt_or_ge ρ 1
     ·linarith only[bad,f10,f15,f19_1,f21,f27,f3,f36,f4_1,f6_1,f9,h13,h14,h7]
     ·obtain f17|f17|f17:=f17
      ·linarith only[bad,f10,f16,f17,f19_1,f27,f36,f4_1,f6_1,f9,g2_1,h13,h14,h7]
      ·linarith only[bad,f10,f16,f17,f19_1,f21,f27,f3,f36,f4_1,f6_1,f9,h13,h7]
      ·linarith only[bad,f10,f17,f19_1,f21,f27,f3,f36,f4_1,f6_1,f9,h13,h14,h7]
    ·obtain h15|h15:=lt_or_ge ρ 1
     ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
      ·linarith only[bad,f10,f15,f20,f20_1,f21,f27,f36,f3_1,f6_1,f9,f97,h13,h7]
      ·linarith only[bad,f10,f15,f20_1,f21,f27,f36,f3_1,f6_1,f9,f97,h13,h15,h7]
     ·obtain f17|f17|f17:=f17
      ·linarith only[bad,f10,f16,f17,f19_1,f27,f36,f3_1,f6_1,f9,f97,h13,h15,h7]
      ·linarith only[bad,f10,f16,f17,f19_1,f21,f27,f36,f3_1,f6_1,f9,f97,h13,h7]
      ·linarith only[bad,f10,f17,f19_1,f21,f27,f36,f3_1,f6_1,f9,f97,h13,h15,h7]
   ·obtain h16|h16:=lt_or_ge x1 2
    ·linarith only[f19_1,f97,g2_1,h16]
    ·obtain h17|h17:=lt_or_ge x2 2
     ·linarith only[f13,f36_1,f6,f97,h17]
     ·obtain h18|h18:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f13,f15,f16,f19_1,f21,f27,f4_1,f9,h18]
      ·linarith only[bad,f10,f13,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h17,h18]
   ·obtain f17|f17|f17:=f17
    ·obtain h19|h19:=lt_or_ge x3 2
     ·obtain h20|h20:=lt_or_ge x4 1
      ·obtain h21|h21:=lt_or_ge x1 1
       ·linarith only[bad,f10,f110_1,f15,f19_1,f27,f36,f4_1,f6_1,f9,f97,g2_1,h19,h21,h7]
       ·linarith only[bad,f10,f110_1,f113_1,f15,f19_1,f27,f36,f3_1,f6_1,f9,f97,h19,h20,h21,h7]
      ·obtain h22|h22:=lt_or_ge x1 2
       ·linarith only[bad,f10,f113,f13,f15,f19_1,f27,f4_1,f9,f97,g2_1,h20,h22]
       ·linarith only[bad,f10,f110_1,f13,f15,f19_1,f27,f3_1,f4,f9,f97,h19,h22]
     ·linarith only[f110,f17,h19]
    ·obtain h23|h23:=lt_or_ge x3 3
     ·linarith only[f110_1,f17,h23]
     ·linarith only[bad,f10,f110,f13,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h23,h7]
    ·linarith only[bad,f10,f13,f17,f19_1,f21,f27,f36,f4_1,f6_1,f9,f97,h7]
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
      ·linarith only[bad,f10,f111,f13,f15,f19,f20,f22,f27,f3_1,f9,h25,h26]
      ·obtain h27|h27:=lt_or_ge x1 2
       ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3_1,f6_1,f9,g2_1,h26,h27]
       ·obtain h28|h28:=lt_or_ge t 3
        ·linarith only[bad,f10,f111,f13,f15,f19,f20,f22,f27,f3_1,f9,h27,h28]
        ·obtain h29|h29:=lt_or_ge x1 3
         ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3_1,f6_1,f9,g2_1,h28,h29]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f27,f3_1,f4_1,f9,h29]
  ·obtain h30|h30:=lt_or_ge x2 1
   ·linarith only[f13,f20_1,f36_1,f6,f7,h30]
   ·obtain h31|h31:=lt_or_ge x3 1
    ·linarith only[f110_1,f20,h31]
    ·obtain h32|h32:=lt_or_ge x4 1
     ·linarith only[bad,f10,f113_1,f13,f16,f20_1,f21,f27,f36,f4_1,f6_1,f9,h30,h32]
     ·obtain h33|h33:=lt_or_ge x1 2
      ·linarith only[bad,f10,f110,f113,f13,f16,f19_1,f27,f3,f4_1,f9,h31,h32,h33]
      ·obtain h34|h34:=lt_or_ge x2 2
       ·linarith only[f13,f20_1,f36_1,f6,g2,h33,h34]
       ·obtain h35|h35:=lt_or_ge ρ 0
        ·linarith only[bad,f10,f110,f13,f16,f19_1,f21,f27,f4_1,f9,h31,h35]
        ·linarith only[bad,f10,f13,f16,f19_1,f21,f27,f36,f4_1,f6_1,f9,h34,h35]
 ·obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
  ·obtain f22|f22:=f22
   ·linarith only[f20,f22]
   ·obtain h36|h36:=lt_or_ge t 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f26,f26_1,f5,f9]
     ·linarith only[f13,f19,f26,f6,h36]
    ·obtain h37|h37:=lt_or_ge x1 1
     ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f3,f4_1,f6_1,f9,h36,h37]
     ·obtain h38|h38:=lt_or_ge t 2
      ·linarith only[bad,f10,f111,f13,f15,f19,f20,f22,f27,f3_1,f9,h37,h38]
      ·linarith only[bad,f10,f112,f13,f15,f20_1,f21,f27,f4_1,f6_1,f9,h38]
  ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f27,f4_1,f5,f9]
theorem bpSdeep1k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  181852*((8*a+20*ρ-8*τ))+2545184*(H)-365911*(y)-2545166*(τ)+3463630*(ucQ76 2 τ)+107903*(i)+426875*(m)-1088896*((a%2))-38338*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bpLdeep1k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep2 s dv info lev)
 linarith only[hL]
theorem bpLdeep1k3 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHdeep3 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0 ≤ 2545184*H+1454816*a+107903*i+426875*m-1088896*x0+3463630*xC-365911*y+3637040*ρ-3999982*τ-4364467:=by
 obtain ⟨_,_,_,⟨f6,f6_1⟩,_,f9,f10,⟨f11,_⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,_,⟨f22,f22_1⟩,⟨f25,f25_1⟩,_,_,_,_,_,⟨f113,f113_1⟩,_,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g1,_⟩,_,_,_,_,⟨_,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2545184*H-1454816*a-107903*i-426875*m+1088896*x0-3463630*xC+365911*y-3637040*ρ+3999982*τ+4364466 := by clear * - bad0;omega
 obtain h1|h1:=lt_or_ge x2 1
 ·linarith only[f13,f19,f22,f25_1,f6,h1]
 ·obtain h2|h2:=lt_or_ge x3 0
  ·obtain h3|h3:=lt_or_ge ρ 2
   ·linarith only[f113_1,f14,f19,f22_1,h2,h3]
   ·obtain h4|h4:=lt_or_ge x4 1
    ·linarith only[f113_1,f16,f19,f22,gC,h2,h3,h4]
    ·linarith only[bad,f10,f14,f16,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,gC_1,h1,h4]
  ·obtain h5|h5:=lt_or_ge τ 2
   ·obtain h6|h6:=lt_or_ge x1 1
    ·linarith only[bad,f10,f14,f15,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,gdv,h1,h6]
    ·linarith only[f11,h5,h6]
   ·linarith only[bad,f10,f113,f16,f19_1,f22_1,f25,f6_1,f9,g1,g6_1,h1,h2,h5]
theorem bpSdeep1k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  181852*((8*a+20*ρ-8*τ))+2545184*(H)-365911*(y)-2545166*(τ)+3463630*(ucQ76 2 τ)+107903*(i)+426875*(m)-1088896*((a%2))-4364467:=by
 have hL:=bpLdeep1k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep3 s dv info lev)
 linarith only[hL]
theorem bpLdeep1k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 2545184*H+1454816*a+107903*i+426875*m-1088896*x0+3463630*xC-365911*y+3637040*ρ-3999982*τ:=by
 obtain ⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,_,f24,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f37,f37_1⟩,_,_,_,f44,f45,f97,_,_,⟨f111,_⟩,_,_,⟨_,f114_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,_⟩,_,⟨g2,g2_1⟩,_,_,_,_,_,⟨_,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -2545184*H-1454816*a-107903*i-426875*m+1088896*x0-3463630*xC+365911*y-3637040*ρ+3999982*τ-1 := by clear * - bad0;omega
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
   ·linarith only[bad,f10,f13,f15,f31,f44,f4_1,f5,f6_1,f9,h2]
  ·linarith only[f14,f19,f44,f7,f8]
  ·linarith only[f13,f19_1,f44,f6,f7,f8]
  ·linarith only[f13,f14,f19,f44,f6,f7,f8]
  ·obtain f20|f20:=f20
   ·obtain h4|h4:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f14,f15,f19,f20,f5,f6,f9,h4]
    ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f5,f6_1,f9,h4]
   ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
    ·obtain h5|h5:=lt_or_ge t 1
     ·linarith only[bad,f10,f13,f15,f19,f31,f45,f5,f6,f9,h5]
     ·linarith only[bad,f10,f13,f15,f20,f31,f45,f4_1,f6_1,f9,h5]
    ·linarith only[f13,f19,f45,f6,f7]
    ·obtain h6|h6:=lt_or_ge t 1
     ·linarith only[bad,f10,f13,f15,f20,f44,f5,f6,f9,g9,gC,h6]
     ·linarith only[bad,f10,f15,f20,f31,f45,f4_1,f6_1,f9,g9,gC,h6]
    ·linarith only[f14,f19,f45,f7,f8]
    ·linarith only[f13,f20,f45,f6,f7,f8]
    ·linarith only[f13,f14,f44,f45,f6,f7,f8]
    ·obtain h7|h7:=lt_or_ge x7 0
     ·linarith only[f37_1,f45,h7]
     ·obtain h8|h8:=lt_or_ge a 3
      ·obtain h9|h9:=lt_or_ge x1 1
       ·obtain h10|h10:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f15,f20,f44,f5,f6,f9,g9,gC,h10]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f14,f15,f20,f24,f4_1,f6_1,f9,g2_1,h10,h9]
         ·obtain h11|h11:=lt_or_ge x4 0
          ·linarith only[bad,f10,f15,f20,f24,f3,f33_1,f44,f4_1,f6_1,f9,h11,h9]
          ·linarith only[bad,f10,f15,f20,f24,f33,f4_1,f6_1,f9,g2_1,h10,h11,h9]
         ·linarith only[bad,f10,f14,f15,f20,f24,f3,f35,f45,f6_1,f9,h10,h9]
         ·linarith only[f14,f24,f8,h8]
       ·obtain h12|h12:=lt_or_ge x4 0
        ·linarith only[bad,f10,f16,f20,f31,f33_1,f35,f3_1,f45,f6_1,f9,h12,h8,h9]
        ·obtain h13|h13:=lt_or_ge x2 1
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f9,gdv,h13,h8,h9]
         ·linarith only[bad,f10,f11,f13,f16,f20,f33,f3_1,f9,h12,h13,h8,h9]
      ·obtain h14|h14:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,h14,h8]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·obtain h15|h15:=lt_or_ge x1 2
         ·linarith only[bad,f10,f15,f20,f3,f31,f4_1,f6_1,f9,f97,h14,h15]
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f4_1,f9,f97,h15]
        ·obtain h16|h16:=lt_or_ge x1 2
         ·linarith only[bad,f10,f16,f20,f3,f44,f4_1,f6_1,f9,f97,h14,h16]
         ·obtain h17|h17:=lt_or_ge x2 2
          ·linarith only[f11_1,f97,h17]
          ·obtain f17|f17|f17:=f17
           ·linarith only[f11,f17,h17]
           ·linarith only[bad,f10,f13,f16,f17,f20,f31,f35,f45,f4_1,f6_1,f9]
           ·linarith only[bad,f10,f11,f13,f17,f19,f31,f3_1,f4_1,f9,h16,h17]
        ·linarith only[f97,h14]
        ·obtain h18|h18:=lt_or_ge x1 3
         ·obtain h19|h19:=lt_or_ge x5 2
          ·linarith only[f34_1,f97,h19]
          ·linarith only[bad,f10,f15,f16,f20,f31,f34,f4_1,f6_1,f9,g2_1,h18,h19]
         ·obtain h20|h20:=lt_or_ge t 4
          ·obtain h21|h21:=lt_or_ge x5 2
           ·linarith only[f34_1,f97,h21]
           ·linarith only[f34,h20,h21]
          ·obtain h22|h22:=lt_or_ge x1 4
           ·linarith only[bad,f10,f15,f16,f20,f31,f3_1,f6_1,f9,g2_1,h20,h22]
           ·linarith only[bad,f10,f13,f15,f16,f19,f31,f3_1,f4_1,f9,h22]
        ·obtain h23|h23:=lt_or_ge x4 0
         ·obtain h24|h24:=lt_or_ge xC 1
          ·linarith only[f14,f16,f19,f33_1,h23,h24,h8]
          ·obtain h25|h25:=lt_or_ge τ 3
           ·linarith only[f14,f19,f33_1,h23,h25,h8]
           ·linarith only[bad,f10,f16,f20,f3_1,f44,f6_1,f9,f97,g2_1,h14,h25]
         ·obtain h26|h26:=lt_or_ge x6 1
          ·linarith only[f33,f35_1,h14,h23,h26]
          ·obtain h27|h27:=lt_or_ge τ 2
           ·linarith only[bad,f10,f15,f20,f31,f3_1,f6_1,f9,f97,g2_1,h14,h27]
           ·linarith only[bad,f10,f16,f20,f33,f3_1,f6_1,f9,f97,g2_1,h14,h23,h27]
        ·obtain h28|h28:=lt_or_ge t 3
         ·linarith only[f13,f6,f97,h28]
         ·obtain h29|h29:=lt_or_ge x1 3
          ·obtain h30|h30:=lt_or_ge x5 2
           ·linarith only[f34_1,h28,h30]
           ·linarith only[bad,f10,f15,f16,f20,f3,f31,f34,f4_1,f6_1,f9,h29,h30]
          ·obtain h31|h31:=lt_or_ge t 4
           ·obtain h32|h32:=lt_or_ge x5 2
            ·linarith only[f34_1,h28,h32]
            ·linarith only[f34,h31,h32]
           ·obtain h33|h33:=lt_or_ge x1 4
            ·linarith only[bad,f10,f15,f16,f20,f31,f3_1,f6_1,f9,g2_1,h31,h33]
            ·linarith only[bad,f10,f13,f15,f16,f19,f31,f3_1,f4_1,f9,h33]
        ·obtain f17|f17|f17:=f17
         ·obtain h34|h34:=lt_or_ge x1 2
          ·linarith only[bad,f10,f16,f17,f20,f3,f4_1,f6_1,f9,f97,h14,h34]
          ·linarith only[bad,f10,f13,f16,f17,f20,f3_1,f4,f9,f97,h34]
         ·linarith only[bad,f10,f13,f16,f17,f20,f44,f4_1,f6_1,f9,f97]
         ·linarith only[bad,f10,f13,f17,f20,f44,f4_1,f6_1,f9,f97,h14]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4_1,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f20,f97]
    ·obtain h35|h35:=lt_or_ge x6 0
     ·linarith only[f35_1,f44,h35]
     ·obtain h36|h36:=lt_or_ge a 3
      ·obtain h37|h37:=lt_or_ge x1 1
       ·obtain h38|h38:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f15,f20,f44,f5,f6,f9,g9,gC,h38]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f15,f20,f24,f3,f31,f4_1,f6_1,f9,h37,h38]
         ·obtain h39|h39:=lt_or_ge x4 0
          ·linarith only[bad,f10,f15,f20,f24,f33_1,f35,f4_1,f6_1,f9,g2_1,h35,h37,h39]
          ·linarith only[bad,f10,f15,f20,f24,f33,f4_1,f6_1,f9,g2_1,h37,h38,h39]
         ·linarith only[bad,f10,f14,f15,f20,f24,f3,f44,f6_1,f9,h37,h38]
         ·linarith only[f14,f24,f8,h36]
       ·obtain h40|h40:=lt_or_ge x4 0
        ·linarith only[bad,f10,f16,f20,f31,f33_1,f3_1,f44,f6_1,f9,h36,h37,h40]
        ·obtain h41|h41:=lt_or_ge x2 1
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f9,gdv,h36,h37,h41]
         ·linarith only[bad,f10,f11,f13,f16,f20,f33,f3_1,f9,h36,h37,h40,h41]
      ·obtain h42|h42:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,h36,h42]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·obtain h43|h43:=lt_or_ge x1 2
         ·linarith only[bad,f10,f15,f20,f3,f31,f4_1,f6_1,f9,f97,h42,h43]
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f4_1,f9,f97,h43]
        ·obtain h44|h44:=lt_or_ge x1 2
         ·linarith only[bad,f10,f16,f20,f3,f35,f4_1,f6_1,f9,f97,h35,h42,h44]
         ·obtain h45|h45:=lt_or_ge x2 2
          ·linarith only[f11_1,f97,h45]
          ·obtain f17|f17|f17:=f17
           ·linarith only[f11,f17,h45]
           ·linarith only[bad,f10,f13,f16,f17,f20,f31,f35,f4_1,f6_1,f9,h35]
           ·linarith only[bad,f10,f11,f13,f17,f19,f31,f3_1,f4_1,f9,h44,h45]
        ·linarith only[f97,h42]
        ·obtain h46|h46:=lt_or_ge x1 3
         ·obtain h47|h47:=lt_or_ge x5 2
          ·linarith only[f34_1,f97,h47]
          ·linarith only[bad,f10,f15,f16,f20,f3,f31,f34,f4_1,f6_1,f9,h46,h47]
         ·obtain h48|h48:=lt_or_ge t 4
          ·obtain h49|h49:=lt_or_ge x5 2
           ·linarith only[f34_1,f97,h49]
           ·linarith only[f34,h48,h49]
          ·obtain h50|h50:=lt_or_ge x1 4
           ·linarith only[bad,f10,f15,f16,f20,f31,f3_1,f6_1,f9,g2_1,h48,h50]
           ·linarith only[bad,f10,f13,f15,f16,f19,f31,f3_1,f4_1,f9,h50]
        ·obtain h51|h51:=lt_or_ge x4 0
         ·obtain h52|h52:=lt_or_ge xC 1
          ·linarith only[f14,f16,f19,f33_1,h36,h51,h52]
          ·obtain h53|h53:=lt_or_ge τ 3
           ·linarith only[f14,f19,f33_1,h36,h51,h53]
           ·linarith only[bad,f10,f16,f20,f35,f3_1,f6_1,f9,f97,g2_1,h35,h42,h53]
         ·obtain h54|h54:=lt_or_ge x6 1
          ·linarith only[f33,f35_1,h42,h51,h54]
          ·obtain h55|h55:=lt_or_ge x7 1
           ·linarith only[f45,h54,h55]
           ·linarith only[bad,f10,f15,f20,f31,f35,f37,f3_1,f6_1,f9,f97,g2_1,h42,h55]
        ·obtain h56|h56:=lt_or_ge t 3
         ·linarith only[f13,f6,f97,h56]
         ·obtain h57|h57:=lt_or_ge x1 3
          ·obtain h58|h58:=lt_or_ge x5 2
           ·linarith only[f34_1,h56,h58]
           ·linarith only[bad,f10,f15,f16,f20,f3,f31,f34,f4_1,f6_1,f9,h57,h58]
          ·obtain h59|h59:=lt_or_ge t 4
           ·obtain h60|h60:=lt_or_ge x5 2
            ·linarith only[f34_1,h56,h60]
            ·linarith only[f34,h59,h60]
           ·obtain h61|h61:=lt_or_ge x1 4
            ·linarith only[bad,f10,f15,f16,f20,f31,f3_1,f6_1,f9,g2_1,h59,h61]
            ·linarith only[bad,f10,f13,f15,f16,f19,f31,f3_1,f4_1,f9,h61]
        ·obtain f17|f17|f17:=f17
         ·obtain h62|h62:=lt_or_ge x1 2
          ·linarith only[bad,f10,f16,f17,f20,f3,f4_1,f6_1,f9,f97,h42,h62]
          ·linarith only[bad,f10,f13,f16,f17,f20,f3_1,f4,f9,f97,h62]
         ·linarith only[bad,f10,f13,f16,f17,f20,f35,f4_1,f6_1,f9,f97,h35]
         ·linarith only[bad,f10,f13,f17,f20,f35,f4_1,f6_1,f9,f97,h35,h42]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4_1,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f20,f97]
  ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
   ·obtain h63|h63:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f14,f15,f19,f45,f5,f6,f9,h63]
    ·linarith only[bad,f10,f13,f15,f31,f45,f4_1,f5,f6_1,f9,h63]
   ·linarith only[f13,f19,f45,f6,f7]
   ·obtain h64|h64:=lt_or_ge t 1
    ·obtain h65|h65:=lt_or_ge τ 1
     ·linarith only[bad,f10,f13,f14,f15,f19,f5,f6,f9,h64,h65]
     ·linarith only[f14,f45,f7,h65]
    ·linarith only[bad,f10,f13,f15,f31,f45,f4_1,f5,f6_1,f9,h64]
   ·linarith only[f14,f19,f45,f7,f8]
   ·linarith only[f13,f19_1,f45,f6,f7,f8]
   ·linarith only[f13,f14,f19,f45,f6,f7,f8]
   ·obtain f20|f20:=f20
    ·obtain h66|h66:=lt_or_ge t 1
     ·linarith only[bad,f10,f13,f14,f15,f19,f20,f5,f6,f9,h66]
     ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f5,f6_1,f9,h66]
    ·obtain h67|h67:=lt_or_ge x7 0
     ·linarith only[f37_1,f45,h67]
     ·obtain h68|h68:=lt_or_ge a 3
      ·obtain h69|h69:=lt_or_ge x1 1
       ·obtain h70|h70:=lt_or_ge t 1
        ·linarith only[bad,f10,f13,f14,f15,f19,f35,f37,f5,f6,f9,h67,h70]
        ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
         ·linarith only[bad,f10,f14,f15,f20,f24,f4_1,f6_1,f9,g2_1,h69,h70]
         ·obtain h71|h71:=lt_or_ge x4 0
          ·linarith only[bad,f10,f15,f20,f24,f33_1,f35,f45,f4_1,f6_1,f9,g2_1,h69,h71]
          ·linarith only[bad,f10,f15,f20,f24,f33,f4_1,f6_1,f9,g2_1,h69,h70,h71]
         ·linarith only[bad,f10,f14,f15,f20,f24,f3,f35,f45,f6_1,f9,h69,h70]
         ·linarith only[f14,f24,f8,h68]
       ·obtain h72|h72:=lt_or_ge x4 0
        ·linarith only[bad,f10,f16,f20,f31,f33_1,f35,f37,f3_1,f6_1,f9,h67,h68,h69,h72]
        ·obtain h73|h73:=lt_or_ge x2 1
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f9,gdv,h68,h69,h73]
         ·linarith only[bad,f10,f11,f13,f16,f20,f33,f3_1,f9,h68,h69,h72,h73]
      ·obtain h74|h74:=lt_or_ge t 2
       ·linarith only[f13,f19,f6,h68,h74]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·obtain h75|h75:=lt_or_ge x1 2
         ·linarith only[bad,f10,f15,f20,f3,f31,f4_1,f6_1,f9,f97,h74,h75]
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f4_1,f9,f97,h75]
        ·obtain h76|h76:=lt_or_ge x1 2
         ·linarith only[bad,f10,f16,f20,f3,f35,f45,f4_1,f6_1,f9,f97,h74,h76]
         ·obtain h77|h77:=lt_or_ge x2 2
          ·linarith only[f11_1,f97,h77]
          ·obtain f17|f17|f17:=f17
           ·linarith only[f11,f17,h77]
           ·linarith only[bad,f10,f13,f16,f17,f20,f31,f35,f45,f4_1,f6_1,f9]
           ·linarith only[bad,f10,f11,f13,f17,f19,f31,f3_1,f4_1,f9,h76,h77]
        ·linarith only[f97,h74]
        ·obtain h78|h78:=lt_or_ge x1 3
         ·obtain h79|h79:=lt_or_ge x5 2
          ·linarith only[f34_1,f97,h79]
          ·linarith only[bad,f10,f15,f16,f20,f31,f34,f4_1,f6_1,f9,g2_1,h78,h79]
         ·obtain h80|h80:=lt_or_ge t 4
          ·obtain h81|h81:=lt_or_ge x5 2
           ·linarith only[f34_1,f97,h81]
           ·linarith only[f34,h80,h81]
          ·obtain h82|h82:=lt_or_ge x1 4
           ·linarith only[bad,f10,f15,f16,f20,f31,f3_1,f6_1,f9,g2_1,h80,h82]
           ·linarith only[bad,f10,f13,f15,f16,f19,f31,f3_1,f4_1,f9,h82]
        ·obtain h83|h83:=lt_or_ge x4 0
         ·obtain h84|h84:=lt_or_ge xC 1
          ·linarith only[f14,f16,f19,f33_1,h68,h83,h84]
          ·obtain h85|h85:=lt_or_ge τ 3
           ·linarith only[f14,f19,f33_1,h68,h83,h85]
           ·linarith only[bad,f10,f16,f20,f35,f3_1,f45,f6_1,f9,f97,g2_1,h74,h85]
         ·obtain h86|h86:=lt_or_ge x7 1
          ·obtain h87|h87:=lt_or_ge τ 2
           ·linarith only[f19,f31,f37_1,f44,f6,h68,h74,h86,h87]
           ·linarith only[bad,f10,f16,f20,f33,f3_1,f6_1,f9,f97,g2_1,h74,h83,h87]
          ·linarith only[bad,f10,f15,f20,f31,f35,f37,f3_1,f6_1,f9,f97,g2_1,h74,h86]
        ·obtain h88|h88:=lt_or_ge t 3
         ·linarith only[f13,f6,f97,h88]
         ·obtain h89|h89:=lt_or_ge x1 3
          ·obtain h90|h90:=lt_or_ge x5 2
           ·linarith only[f34_1,h88,h90]
           ·linarith only[bad,f10,f15,f16,f20,f3,f31,f34,f4_1,f6_1,f9,h89,h90]
          ·obtain h91|h91:=lt_or_ge t 4
           ·obtain h92|h92:=lt_or_ge x5 2
            ·linarith only[f34_1,h88,h92]
            ·linarith only[f34,h91,h92]
           ·obtain h93|h93:=lt_or_ge x1 4
            ·linarith only[bad,f10,f15,f16,f20,f31,f3_1,f6_1,f9,g2_1,h91,h93]
            ·linarith only[bad,f10,f13,f15,f16,f19,f31,f3_1,f4_1,f9,h93]
        ·obtain f17|f17|f17:=f17
         ·obtain h94|h94:=lt_or_ge x1 2
          ·linarith only[bad,f10,f16,f17,f20,f3,f4_1,f6_1,f9,f97,h74,h94]
          ·linarith only[bad,f10,f13,f16,f17,f20,f3_1,f4,f9,f97,h94]
         ·linarith only[bad,f10,f13,f16,f17,f20,f35,f45,f4_1,f6_1,f9,f97]
         ·linarith only[bad,f10,f13,f17,f20,f35,f45,f4_1,f6_1,f9,f97,h74]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4_1,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f20,f97]
   ·obtain h95|h95:=lt_or_ge t 1
    ·obtain h96|h96:=lt_or_ge x3 1
     ·obtain h97|h97:=lt_or_ge x4 (-1)
      ·obtain h98|h98:=lt_or_ge xC 1
       ·linarith only[f14,f16,f19,f33_1,f7,h97,h98]
       ·obtain h99|h99:=lt_or_ge τ 3
        ·linarith only[f14,f19,f33_1,f7,h97,h99]
        ·linarith only[f12_1,f19,f31,f6,h95,h96,h99]
      ·obtain h100|h100:=lt_or_ge x7 0
       ·linarith only[f13,f19,f33,f44,f45,f6,f7,h100,h97]
       ·linarith only[bad,f10,f13,f15,f35,f37,f5,f6,f7,f9,g9,gC,h100,h95]
     ·obtain h101|h101:=lt_or_ge x2 3
      ·obtain f17|f17|f17:=f17
       ·obtain h102|h102:=lt_or_ge x2 2
        ·obtain h103|h103:=lt_or_ge x7 0
         ·linarith only[f11_1,f12,f13,f19,f44,f45,f6,f7,h102,h103,h96]
         ·linarith only[bad,f10,f12,f13,f15,f35,f37,f5,f6,f7,f9,h103,h95,h96]
        ·linarith only[f11,f17,h102]
       ·linarith only[f11_1,f17,h101]
       ·linarith only[bad,f10,f11_1,f12,f13,f17,f5,f6,f7,f9,h101,h95,h96]
      ·obtain h104|h104:=lt_or_ge x7 (-2)
       ·obtain f18|f18|f18:=f18
        ·linarith only[f13,f14,f18,f19,f44,f45,f6,f7,h104]
        ·linarith only[bad,f10,f13,f14,f16,f18,f19,f5,f6,f9,h95]
        ·linarith only[bad,f10,f13,f14,f18,f19,f44,f45,f5,f6,f9,h104,h95]
       ·linarith only[bad,f10,f11,f13,f16,f35,f37,f5,f6,f7,f9,h101,h104,h95]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f13,f15,f19_1,f20,f31,f4_1,f6_1,f9,h95]
     ·obtain h105|h105:=lt_or_ge x1 1
      ·obtain f24|f24|f24|⟨f24,f24_1⟩:=f24
       ·linarith only[bad,f10,f15,f20,f24,f3,f31,f4_1,f6_1,f9,h105,h95]
       ·obtain h106|h106:=lt_or_ge x5 1
        ·linarith only[f34_1,h106,h95]
        ·linarith only[bad,f10,f15,f16,f20,f24,f34,f4_1,f6_1,f9,g2_1,h105,h106]
       ·linarith only[bad,f10,f14,f15,f16,f20,f24,f3,f6_1,f9,h105,h95]
       ·linarith only[f14,f24,f8,g2_1,h105]
      ·obtain h107|h107:=lt_or_ge t 2
       ·obtain h108|h108:=lt_or_ge x5 1
        ·linarith only[f34_1,h108,h95]
        ·linarith only[f34,h107,h108]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·obtain h109|h109:=lt_or_ge x1 2
         ·linarith only[bad,f10,f15,f20,f31,f3_1,f6_1,f9,f97,g2_1,h107,h109]
         ·linarith only[bad,f10,f13,f15,f19,f31,f3_1,f4_1,f9,f97,h109]
        ·obtain h110|h110:=lt_or_ge x1 2
         ·obtain h111|h111:=lt_or_ge x2 2
          ·linarith only[f11_1,f97,h111]
          ·obtain f17|f17|f17:=f17
           ·linarith only[f11,f17,h111]
           ·linarith only[bad,f10,f16,f17,f20,f31,f3_1,f6_1,f9,g2_1,h107,h110]
           ·linarith only[bad,f10,f11,f17,f20,f31,f3_1,f6_1,f9,g2_1,h107,h110,h111]
         ·obtain h112|h112:=lt_or_ge x2 2
          ·linarith only[f11_1,f97,h112]
          ·obtain f17|f17|f17:=f17
           ·linarith only[f11,f17,h112]
           ·linarith only[bad,f10,f13,f16,f17,f19,f31,f3_1,f4_1,f9,h110]
           ·linarith only[bad,f10,f11,f13,f17,f19,f31,f3_1,f4_1,f9,h110,h112]
        ·linarith only[f97,h107]
        ·obtain h113|h113:=lt_or_ge x1 3
         ·obtain h114|h114:=lt_or_ge x5 2
          ·linarith only[f34_1,f97,h114]
          ·linarith only[bad,f10,f15,f16,f20,f31,f34,f4_1,f6_1,f9,g2_1,h113,h114]
         ·obtain h115|h115:=lt_or_ge t 4
          ·obtain h116|h116:=lt_or_ge x5 2
           ·linarith only[f34_1,f97,h116]
           ·linarith only[f34,h115,h116]
          ·obtain h117|h117:=lt_or_ge x1 4
           ·linarith only[bad,f10,f15,f16,f20,f31,f3_1,f6_1,f9,g2_1,h115,h117]
           ·linarith only[bad,f10,f13,f15,f16,f19,f31,f3_1,f4_1,f9,h117]
        ·obtain h118|h118:=lt_or_ge x4 0
         ·obtain h119|h119:=lt_or_ge xC 1
          ·linarith only[bad,f10,f16,f19,f31,f33_1,f3_1,f9,g2,h105,h118,h119]
          ·obtain h120|h120:=lt_or_ge x2 2
           ·linarith only[bad,f10,f11_1,f19,f31,f33_1,f3_1,f9,g2,h105,h118,h119,h120]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,h120]
            ·linarith only[bad,f10,f16,f17,f19,f31,f3_1,f6_1,f9,f97,h105,h107]
            ·linarith only[bad,f10,f11,f17,f19,f31,f3_1,f6_1,f9,f97,h105,h107,h120]
         ·obtain h121|h121:=lt_or_ge x7 1
          ·linarith only[f33,f44,f45,h107,h118,h121]
          ·linarith only[bad,f10,f15,f19,f31,f35,f37,f3_1,f6_1,f9,f97,h105,h107,h121]
        ·obtain h122|h122:=lt_or_ge t 3
         ·linarith only[f13,f6,f97,h122]
         ·obtain h123|h123:=lt_or_ge x1 3
          ·obtain h124|h124:=lt_or_ge x5 2
           ·linarith only[f34_1,h122,h124]
           ·linarith only[bad,f10,f15,f16,f20,f3,f31,f34,f4_1,f6_1,f9,h123,h124]
          ·obtain h125|h125:=lt_or_ge t 4
           ·obtain h126|h126:=lt_or_ge x5 2
            ·linarith only[f34_1,h122,h126]
            ·linarith only[f34,h125,h126]
           ·obtain h127|h127:=lt_or_ge x1 4
            ·linarith only[bad,f10,f15,f16,f20,f31,f3_1,f6_1,f9,g2_1,h125,h127]
            ·linarith only[bad,f10,f13,f15,f16,f19,f31,f3_1,f4_1,f9,h127]
        ·obtain f17|f17|f17:=f17
         ·obtain h128|h128:=lt_or_ge x1 2
          ·linarith only[bad,f10,f16,f17,f20,f3_1,f6_1,f9,f97,g2_1,h107,h128]
          ·linarith only[bad,f10,f13,f16,f17,f20,f3_1,f4,f9,f97,h128]
         ·obtain h129|h129:=lt_or_ge x1 2
          ·linarith only[bad,f10,f16,f17,f20,f31,f3_1,f6_1,f9,g2_1,h107,h129]
          ·linarith only[bad,f10,f13,f16,f17,f19,f31,f3_1,f9,f97,h129]
         ·linarith only[bad,f10,f13,f17,f20,f31,f4_1,f6_1,f9,f97,h107]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4_1,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f20,f97]
 ·obtain f20|f20:=f20
  ·obtain h130|h130:=lt_or_ge x5 1
   ·linarith only[bad,f10,f111,f114_1,f13,f14,f15,f19,f20,f5,f9,h130]
   ·obtain h131|h131:=lt_or_ge x7 1
    ·linarith only[bad,f10,f15,f19,f20,f31,f34,f5,f6_1,f9,g8_1,h130,h131]
    ·obtain h132|h132:=lt_or_ge x3 0
     ·obtain h133|h133:=lt_or_ge x4 2
      ·linarith only[f12_1,f19,f31,f33_1,f34,f6_1,f8,h130,h132,h133]
      ·obtain h134|h134:=lt_or_ge x5 2
       ·linarith only[f12_1,f13,f33,f34_1,f6,f8,h132,h133,h134]
       ·obtain h135|h135:=lt_or_ge x7 2
        ·linarith only[f33,f34,g8_1,h133,h134,h135]
        ·obtain h136|h136:=lt_or_ge ρ (-2)
         ·obtain h137|h137:=lt_or_ge x3 (-1)
          ·obtain h138|h138:=lt_or_ge x1 4
           ·linarith only[f13,f19_1,f31,f8,g2_1,h136,h138]
           ·obtain h139|h139:=lt_or_ge x5 3
            ·linarith only[f13,f19,f31,f34_1,f6,f8,h136,h139]
            ·linarith only[bad,f10,f13,f15,f19_1,f31,f34,f4_1,f6_1,f8,f9,h139]
          ·linarith only[f12,h136,h137]
         ·linarith only[bad,f10,f13,f15,f19_1,f20,f34,f4_1,f6_1,f9,h134,h136]
     ·linarith only[bad,f10,f12,f13,f15,f19_1,f20,f34,f4_1,f6_1,f9,h130,h132]
  ·obtain h140|h140:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f19,f31,f5,f6,f9,h140]
   ·obtain h141|h141:=lt_or_ge x1 1
    ·linarith only[bad,f10,f15,f20,f3,f31,f4_1,f6_1,f8,f9,h140,h141]
    ·obtain h142|h142:=lt_or_ge t 2
     ·linarith only[bad,f10,f111,f13,f15,f20,f31,f3_1,f9,g9,gC,h141,h142]
     ·obtain h143|h143:=lt_or_ge x1 2
      ·linarith only[bad,f10,f15,f20,f31,f3_1,f6_1,f9,g2_1,g9,gC,h142,h143]
      ·obtain h144|h144:=lt_or_ge t 3
       ·linarith only[bad,f10,f111,f13,f15,f20,f31,f3_1,f9,g9,gC,h143,h144]
       ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f8,f9,h144]
 ·obtain f20|f20:=f20
  ·obtain h145|h145:=lt_or_ge x5 1
   ·linarith only[bad,f10,f111,f114_1,f13,f14,f15,f19,f20,f5,f9,h145]
   ·obtain h146|h146:=lt_or_ge x3 0
    ·obtain h147|h147:=lt_or_ge x4 2
     ·linarith only[f12_1,f31,f33_1,f8,h146,h147]
     ·linarith only[bad,f10,f13,f15,f19_1,f31,f33,f4_1,f8,f9,h147]
    ·linarith only[bad,f10,f12,f13,f15,f19_1,f20,f34,f4_1,f6_1,f9,h145,h146]
  ·obtain h148|h148:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f31,f5,f6,f9,g9,gC,h148]
   ·linarith only[bad,f10,f13,f15,f20,f31,f4_1,f6_1,f9,g9,gC,h148]
theorem bpSdeep1k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  181852*((8*a+20*ρ-8*τ))+2545184*(H)-365911*(y)-2545166*(τ)+3463630*(ucQ76 2 τ)+107903*(i)+426875*(m)-1088896*((a%2))+0:=by
 have hL:=bpLdeep1k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep4 s dv info lev)
 linarith only[hL]
theorem bpCdeep1 {j:ℕ} (lev:2≤j) :
 uAC676 ⟨181852,2545184,0,-365911,-2545166,3463630,0⟩ bpRdeep1 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=bpSdeep1k0 s div info lev
  norm_num [bpRdeep1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSdeep1k1 s div info lev
  norm_num [bpRdeep1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSdeep1k2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bpRdeep1,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bpSdeep1k3 s div info lev
  norm_num [bpRdeep1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSdeep1k4 s div info lev
  norm_num [bpRdeep1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEdeep1 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:bpRdeep1.total
  ((⟨181852,2545184,0,-365911,-2545166,3463630,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRdeep1
   3999979 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRdeep1,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
-- BPROWS77 }
end ProximityPrize.SubmissionBinaryLower.ufn.J60
