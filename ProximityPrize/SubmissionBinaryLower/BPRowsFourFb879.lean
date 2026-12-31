import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000

def bxRfour5 : Rate:=⟨6042284,3540920,393693,886468,107903,728414,426875⟩
theorem bxLfour5k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1688432*H+2311568*a+107903*i+426875*m-886468*x1+2410542*xC-77637*y+5778920*ρ-4200000*τ+6042284:=by
 obtain ⟨_,_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,_,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨f27,f27_1⟩,_,_,_,_,_,_,_,_,⟨g2,_⟩,_,⟨g4,g4_1⟩,_,_,_,_,_,⟨_,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1688432*H-2311568*a-107903*i-426875*m+886468*x1-2410542*xC+77637*y-5778920*ρ+4200000*τ-6042285 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19_1,f20,f4_1,f9]
  ·linarith only[f19,f20]
 ·obtain h1|h1:=lt_or_ge x3 1
  ·obtain h2|h2:=lt_or_ge x7 (-1)
   ·linarith only[f12_1,f14,f18,f20,f27_1,f6,h1,h2]
   ·obtain h3|h3:=lt_or_ge a 2
    ·obtain h4|h4:=lt_or_ge t 1
     ·obtain h5|h5:=lt_or_ge ρ 1
      ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
       ·linarith only[bad,f10,f13,f14,f15,f19,f19_1,f20,f5,f9]
       ·obtain h6|h6:=lt_or_ge x7 0
        ·linarith only[f14,f19_1,f20,f27_1,f6,h5,h6]
        ·linarith only[f13,f19,f27,f6,h4,h5,h6]
      ·obtain h7|h7:=lt_or_ge x2 2
       ·linarith only[bad,f10,f11_1,f13,f15,f18_1,f5,f7,f9,h5,h7]
       ·linarith only[f11,f12_1,f13,f27,f6,h1,h2,h4,h7]
     ·obtain h8|h8:=lt_or_ge x5 (-2)
      ·obtain h9|h9:=lt_or_ge xC 1
       ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[f14,f18,f19,f25_1,f7,h8]
        ·linarith only[bad,f10,f14,f16,f19_1,f25_1,f27,f5,f6_1,f9,h2,h8,h9]
       ·obtain h10|h10:=lt_or_ge τ 5
        ·linarith only[bad,f10,f14,f25_1,f27,f5,f6_1,f9,h10,h2,h3,h8,h9]
        ·linarith only[bad,f10,f14,f18_1,f27,f6_1,f9,g10_1,g2,h10,h2,h3,h9]
      ·obtain h11|h11:=lt_or_ge x6 1
       ·linarith only[f26_1,h11,h4]
       ·obtain h12|h12:=lt_or_ge x7 0
        ·linarith only[f25,f26,f27_1,h11,h12,h8]
        ·linarith only[bad,f10,f14,f15,f18_1,f26,f27,f5,f6_1,f9,h11,h12,h3]
    ·obtain h13|h13:=lt_or_ge x6 1
     ·linarith only[f13,f18,f26_1,f6,h13,h3]
     ·obtain h14|h14:=lt_or_ge x9 1
      ·linarith only[g10_1,h14,h3]
      ·obtain h15|h15:=lt_or_ge x7 0
       ·obtain h16|h16:=lt_or_ge ρ 1
        ·linarith only[f14,f18,f20,f27_1,f6,h15,h16]
        ·obtain h17|h17:=lt_or_ge x4 2
         ·linarith only[f18,f24_1,f26,f27_1,h13,h15,h16,h17,h3]
         ·linarith only[bad,f10,f12_1,f16,f18_1,f20,f24,f27,f4_1,f6_1,f9,h1,h17,h2]
       ·obtain h18|h18:=lt_or_ge x3 0
        ·linarith only[bad,f10,f12_1,f14,f15,f16,f18_1,f20,f4_1,f9,h18]
        ·obtain h19|h19:=lt_or_ge a 5
         ·obtain h20|h20:=lt_or_ge x9 2
          ·obtain h21|h21:=lt_or_ge x2 2
           ·linarith only[bad,f10,f11_1,f15,f18_1,f26,f6_1,f9,g10_1,g2,g4,h13,h14,h18,h21]
           ·linarith only[bad,f10,f11,f16,f18_1,f27,f6_1,f9,g10_1,g2,g4,h15,h18,h20,h21]
          ·obtain h22|h22:=lt_or_ge τ 4
           ·linarith only[bad,f10,f13,f15,f18_1,f4,f9,g2,g4,h18,h20,h22]
           ·linarith only[bad,f10,f16,f18_1,f27,f6_1,f9,g2,g4,h15,h18,h19,h20,h22]
         ·obtain h23|h23:=lt_or_ge t 3
          ·linarith only[bad,f10,f13,f15,f27,f6,f9,g10_1,g2,g4,h15,h18,h19,h23]
          ·obtain h24|h24:=lt_or_ge x5 (-1)
           ·linarith only[bad,f10,f16,f18_1,f20,f25_1,f27,f4_1,f6_1,f9,g4,h15,h18,h24]
           ·obtain h25|h25:=lt_or_ge x6 2
            ·linarith only[f26_1,h23,h25]
            ·linarith only[bad,f10,f13,f16,f18_1,f25,f26,f4_1,f6_1,f9,g4,h18,h24,h25]
  ·obtain h26|h26:=lt_or_ge x7 (-2)
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[f13,f18,f19,f20,f27_1,f6,f7,h26]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f13,f14,f17,f19_1,f27_1,f6,f7,h26]
     ·obtain h27|h27:=lt_or_ge x2 5
      ·linarith only[f11_1,f17,h27]
      ·obtain h28|h28:=lt_or_ge x4 3
       ·linarith only[f11,f24_1,h27,h28]
       ·obtain h29|h29:=lt_or_ge x3 2
        ·linarith only[bad,f10,f14,f16,f18_1,f20,f24,f4_1,f9,g4_1,h28,h29]
        ·obtain h30|h30:=lt_or_ge x5 (-9)
         ·obtain h31|h31:=lt_or_ge ρ 5
          ·linarith only[bad,f10,f14,f16,f19_1,f20,f25_1,f4_1,f9,h30,h31]
          ·obtain h32|h32:=lt_or_ge x3 3
           ·obtain h33|h33:=lt_or_ge x4 4
            ·linarith only[f19_1,f24_1,f25_1,f7,h30,h31,h33]
            ·linarith only[bad,f10,f14,f16,f18_1,f20,f24,f4_1,f9,g4_1,h32,h33]
           ·obtain h34|h34:=lt_or_ge x7 (-6)
            ·linarith only[bad,f10,f13,f14,f16,f19_1,f20,f27_1,f5,f6,f9,h34]
            ·linarith only[bad,f10,f12,f13,f16,f18_1,f27,f5,f6_1,f7,f9,h32,h34]
         ·obtain h35|h35:=lt_or_ge t 1
          ·linarith only[bad,f10,f13,f16,f18_1,f24,f25,f5,f6,f9,h28,h30,h35]
          ·obtain h36|h36:=lt_or_ge x6 1
           ·linarith only[f26_1,h35,h36]
           ·linarith only[bad,f10,f12,f16,f18_1,f20,f25,f26,f4_1,f6_1,f9,h29,h30,h36]
     ·linarith only[bad,f10,f13,f14,f17,f19_1,f20,f27_1,f5,f6,f9,h26]
   ·obtain h37|h37:=lt_or_ge xC 2
    ·obtain h38|h38:=lt_or_ge x2 3
     ·obtain h39|h39:=lt_or_ge x5 (-2)
      ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
       ·linarith only[f12,f18,f19,f25_1,f7,h1,h39]
       ·linarith only[f11_1,f12,f19_1,f25_1,f7,h1,h38,h39]
      ·linarith only[bad,f10,f12,f13,f15,f18_1,f25,f4_1,f5,f9,h1,h39]
     ·linarith only[f11,f16,h37,h38]
    ·obtain h40|h40:=lt_or_ge x4 2
     ·linarith only[bad,f10,f12,f13,f18_1,f24_1,f5,f7,f9,h1,h37,h40]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f17,f24,h40]
      ·linarith only[bad,f10,f13,f16,f17,f18_1,f20,f27,f4_1,f6_1,f9,h26]
      ·linarith only[bad,f10,f12,f13,f17,f18_1,f24,f27,f4_1,f6_1,f9,h1,h26,h40]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f19_1,f4_1,f9]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f19_1,f4_1,f9]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
theorem bxSfour5k0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  288946*((8*a+20*ρ-8*τ))+1688432*(H)-77637*(y)-1888432*(τ)+2410542*(ucQ76 4 τ)+107903*(i)+426875*(m)-886468*((a%2))+6042284:=by
 have hL:=bxLfour5k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour0 s dv lev)
 linarith only[hL]
theorem bxLfour5k1 (H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour1 H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1688432*H+2311568*a+107903*i+426875*m-886468*x1+2410542*xC-77637*y+5778920*ρ-4200000*τ+3540920:=by
 obtain ⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f24,f25,⟨f30,f30_1⟩,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,_,_,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,⟨g5,g5_1⟩,_,⟨g7,_⟩,_,_,_,⟨g11,g11_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1688432*H-2311568*a-107903*i-426875*m+886468*x1-2410542*xC+77637*y-5778920*ρ+4200000*τ-3540921 := by clear * - bad0;omega
 obtain f25|⟨f25,f25_1⟩:=f25
 ·obtain f20|f20|f20|f20:=f20
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h1|h1:=lt_or_ge x4 0
    ·obtain f21|f21:=f21
     ·linarith only[f20,f21]
     ·obtain h2|h2:=lt_or_ge x9 1
      ·linarith only[f12_1,f13,f18,f20,f25,f34,f6,h1,h2]
      ·obtain h3|h3:=lt_or_ge x2 2
       ·obtain h4|h4:=lt_or_ge x7 1
        ·linarith only[f12_1,f13,f32_1,f34_1,f6,f8,h1,h2,h4]
        ·linarith only[bad,f10,f15,f19_1,f20,f25,f3,f32,f4_1,f6_1,f9,h3,h4]
       ·obtain h5|h5:=lt_or_ge x4 (-1)
        ·obtain h6|h6:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,f18,f21,f32_1,f6,f8,h5,h6]
         ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f32,f4_1,f6_1,f9,h6]
        ·obtain h7|h7:=lt_or_ge t 2
         ·linarith only[f13,f18,f6,g3,h3,h7]
         ·linarith only[bad,f10,f15,f19_1,f20,f3_1,f4_1,f6_1,f9,g5,h3,h5,h7]
    ·linarith only[bad,f10,f12,f13,f15,f19_1,f20,f5,f7,f9,h1]
   ·linarith only[f19,f20]
  ·obtain h8|h8:=lt_or_ge x4 1
   ·obtain h9|h9:=lt_or_ge x6 (-2)
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·linarith only[f18,f19,f25,f31_1,f7,h9]
     ·obtain h10|h10:=lt_or_ge x7 1
      ·linarith only[f12_1,f19_1,f20,f25,f31_1,f32_1,f6,h10,h8,h9]
      ·obtain f24|f24|f24|f24:=f24
       ·linarith only[f12_1,f19_1,f24,f25,f31_1,h8,h9]
       ·obtain h11|h11:=lt_or_ge xC 2
        ·linarith only[f16,f19_1,f20,f24,f31_1,f32,f6_1,h10,h11,h9]
        ·obtain h12|h12:=lt_or_ge τ 6
         ·linarith only[f19_1,f20,f24,f31_1,f32,f6_1,h10,h12,h9]
         ·obtain h13|h13:=lt_or_ge x5 2
          ·linarith only[f30_1,h12,h13]
          ·linarith only[bad,f10,f12_1,f16,f18_1,f20,f24,f30,f4_1,f9,h13,h8]
       ·linarith only[f19_1,f24,f25,f31_1,f7,h9]
       ·obtain h14|h14:=lt_or_ge x3 3
        ·linarith only[f11_1,f12_1,f19_1,f25,f31_1,h14,h8,h9]
        ·obtain h15|h15:=lt_or_ge x5 2
         ·linarith only[f11,f30_1,h14,h15]
         ·linarith only[bad,f10,f12_1,f16,f18_1,f20,f24,f25,f30,f4_1,h15,h8]
    ·obtain h16|h16:=lt_or_ge t 1
     ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·obtain h17|h17:=lt_or_ge ρ 0
       ·linarith only[f18,f20,f6,f8,h16,h17]
       ·linarith only[bad,f10,f13,f15,f19,f19_1,f5,f7,f9,h17]
      ·obtain h18|h18:=lt_or_ge x3 2
       ·obtain h19|h19:=lt_or_ge x5 1
        ·linarith only[f19,f30_1,h19]
        ·linarith only[f11_1,f30,h18,h19]
       ·linarith only[f11,f12_1,f13,f31,f6,h16,h18,h8,h9]
     ·obtain h20|h20:=lt_or_ge x2 1
      ·obtain h21|h21:=lt_or_ge x7 1
       ·linarith only[f32_1,h16,h21]
       ·obtain h22|h22:=lt_or_ge x10 0
        ·linarith only[f31,f32,f34,g11_1,h21,h22,h9]
        ·obtain h23|h23:=lt_or_ge x8 0
         ·linarith only[f31,f32,f33_1,h21,h23,h9]
         ·linarith only[bad,f10,f15,f18_1,f25,f3,f32,f33,f4_1,f6_1,f9,h20,h21,h23]
      ·obtain h24|h24:=lt_or_ge x7 1
       ·linarith only[f32_1,h16,h24]
       ·obtain h25|h25:=lt_or_ge x10 0
        ·linarith only[f31,f32,f34,g11_1,h24,h25,h9]
        ·obtain h26|h26:=lt_or_ge x8 0
         ·linarith only[f31,f32,f33_1,h24,h26,h9]
         ·obtain h27|h27:=lt_or_ge a 5
          ·obtain h28|h28:=lt_or_ge x10 1
           ·obtain h29|h29:=lt_or_ge x2 2
            ·obtain h30|h30:=lt_or_ge x3 2
             ·obtain h31|h31:=lt_or_ge x5 1
              ·linarith only[f18,f25,f30_1,f32,f34,g11_1,g3,h20,h24,h28,h31]
              ·linarith only[f11_1,f30,h30,h31]
             ·linarith only[bad,f10,f11,f16,f18_1,f33,f34,f3_1,f6_1,f9,g11_1,g3_1,h26,h28,h29,h30]
            ·obtain h32|h32:=lt_or_ge x4 0
             ·linarith only[f12_1,f18,f20,f32,f34,f6,g11_1,g3,h24,h28,h29,h32]
             ·obtain h33|h33:=lt_or_ge τ 4
              ·obtain h34|h34:=lt_or_ge x3 2
               ·linarith only[bad,f10,f11_1,f15,f32,f34,f3_1,f4,f6_1,f9,g11_1,g5,h24,h28,h29,h32,h34]
               ·linarith only[f11,h33,h34]
              ·obtain f24|f24|f24|f24:=f24
               ·linarith only[f24,g3,h29]
               ·obtain h35|h35:=lt_or_ge t 3
                ·linarith only[bad,f10,f13,f15,f18_1,f33,f3_1,f9,h26,h27,h29,h33,h35]
                ·linarith only[f18_1,f24,f6_1,h27,h35]
               ·linarith only[f24,h33]
               ·obtain h36|h36:=lt_or_ge x6 (-1)
                ·linarith only[f31_1,f33,f34,g11_1,h26,h28,h36]
                ·linarith only[bad,f10,f13,f15,f18_1,f24,f3_1,g7,h27,h29,h33,h36]
           ·obtain f24|f24|f24|f24:=f24
            ·linarith only[f24,g3,h20]
            ·linarith only[bad,f10,f15,f18_1,f20,f24,f34_1,f4_1,f6_1,f9,g11,h27,h28]
            ·obtain h37|h37:=lt_or_ge x3 2
             ·obtain h38|h38:=lt_or_ge x5 1
              ·linarith only[bad,f10,f15,f18_1,f20,f32,f3_1,f4_1,f6_1,f9,gdv,h20,h24,h38]
              ·linarith only[f11_1,f30,h37,h38]
             ·linarith only[f11,f24,h37]
            ·obtain h39|h39:=lt_or_ge x2 2
             ·obtain f36|f36|f36|f36|f36|f36|f36|f36|f36:=f36
              ·linarith only[f12_1,f18_1,f31,f36,g3_1,h39,h8,h9]
              ·obtain h40|h40:=lt_or_ge x3 2
               ·obtain h41|h41:=lt_or_ge x5 1
                ·linarith only[bad,f10,f15,f18_1,f20,f24,f32,f3_1,f6_1,g3_1,gdv,h20,h24,h41]
                ·linarith only[f11_1,f30,h40,h41]
               ·linarith only[f11,f36,h40]
              ·linarith only[f36,g3_1,h39]
              ·linarith only[bad,f10,f15,f18_1,f24,f25,f31,f34_1,f36,f6_1,g11,g2,h20,h28,h9]
              ·linarith only[bad,f10,f15,f16,f18_1,f24,f34_1,f36,f3_1,f6_1,g11,g3_1,h28,h39]
              ·linarith only[bad,f10,f15,f18_1,f20,f24,f25,f36,f3_1,g3_1,h39]
              ·linarith only[bad,f10,f15,f16,f18_1,f24,f25,f36,f3_1,g3_1]
              ·obtain h42|h42:=lt_or_ge x9 1
               ·linarith only[f18_1,f36,f6_1,g11,g3_1,h28,h39,h42]
               ·obtain h43|h43:=lt_or_ge x6 0
                ·linarith only[f18_1,f31_1,f34_1,f36,f6_1,g3_1,h39,h42,h43]
                ·linarith only[bad,f10,f15,f18_1,f20,f24,f31,f34_1,f3_1,f6_1,g11,g3_1,h28,h39,h43]
              ·linarith only[bad,f15,f16,f18_1,f24,f25,f34_1,f36,f3_1,f6_1,g11,g3_1,h28,h39]
             ·obtain h44|h44:=lt_or_ge H 3
              ·obtain h45|h45:=lt_or_ge x9 1
               ·linarith only[f18_1,f6_1,g11,h27,h28,h44,h45]
               ·linarith only[bad,f10,f15,f18_1,f20,f24,f34_1,f3_1,f6_1,g11,h27,h28,h39,h45]
              ·obtain h46|h46:=lt_or_ge ρ 0
               ·linarith only[bad,f10,f15,f18_1,f24,f25,f3_1,h27,h39,h44,h46]
               ·linarith only[bad,f10,f16,f18_1,f24,f31,f3_1,f4,h39,h44,h46,h9]
          ·obtain h47|h47:=lt_or_ge t 3
           ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
            ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f3_1,f9,g3_1,h27]
            ·linarith only[f13,f19_1,f6,h27,h47]
           ·obtain h48|h48:=lt_or_ge x4 0
            ·linarith only[bad,f10,f12_1,f15,f16,f18_1,f20,f25,f4_1,f9,h48]
            ·obtain h49|h49:=lt_or_ge x7 2
             ·linarith only[f32_1,h47,h49]
             ·obtain f24|f24|f24|f24:=f24
              ·linarith only[f24,h27]
              ·linarith only[bad,f10,f16,f18_1,f20,f24,f32,f4_1,f6_1,f9,g5,h48,h49]
              ·linarith only[bad,f10,f15,f18_1,f24,f32,f4_1,f6_1,f9,g5,h27,h48,h49]
              ·obtain h50|h50:=lt_or_ge x3 3
               ·linarith only[bad,f10,f11_1,f15,f18_1,f24,f32,f4_1,f6_1,g5,h27,h48,h49,h50]
               ·linarith only[bad,f10,f11,f16,f18_1,f20,f24,f31,f32,f4_1,f6_1,h49,h50,h9]
   ·obtain h51|h51:=lt_or_ge x6 (-4)
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·linarith only[f18,f19,f25,f31_1,f7,h51]
     ·obtain h52|h52:=lt_or_ge x8 (-2)
      ·obtain f17|f17|f17:=f17
       ·linarith only[f13,f17,f19_1,f25,f33_1,f6,f7,h52]
       ·obtain h53|h53:=lt_or_ge x3 5
        ·linarith only[f11_1,f17,h53]
        ·obtain h54|h54:=lt_or_ge x5 3
         ·linarith only[f11,f30_1,h53,h54]
         ·obtain h55|h55:=lt_or_ge x8 (-4)
          ·obtain h56|h56:=lt_or_ge x3 7
           ·linarith only[f11_1,f13,f19_1,f25,f33_1,f6,f7,h55,h56]
           ·obtain h57|h57:=lt_or_ge x5 4
            ·linarith only[f11,f30_1,h56,h57]
            ·obtain h58|h58:=lt_or_ge x11 2
             ·linarith only[f16,f30,gC,h57,h58]
             ·linarith only[bad,f10,f13,f16,f18_1,f20,f25,f5,f9,gC_1,h58]
          ·obtain h59|h59:=lt_or_ge x10 (-2)
           ·linarith only[f13,f19_1,f33,f34,f6,f7,g11_1,h55,h59]
           ·obtain h60|h60:=lt_or_ge x4 2
            ·linarith only[bad,f10,f16,f18_1,f20,f25,f30,f4_1,f9,g5_1,h54,h60]
            ·obtain h61|h61:=lt_or_ge x6 (-8)
             ·obtain h62|h62:=lt_or_ge x3 7
              ·linarith only[bad,f10,f11_1,f16,f19_1,f25,f31_1,f33,f5,f6_1,f9,h55,h61,h62]
              ·linarith only[bad,f10,f11,f13,f16,f18_1,f20,f33,f4_1,f6_1,f9,h55,h62]
             ·obtain h63|h63:=lt_or_ge t 2
              ·linarith only[bad,f10,f13,f16,f18_1,f30,f31,f4_1,f6,f9,h54,h61,h63]
              ·linarith only[bad,f10,f12,f13,f16,f18_1,f31,f4_1,f6_1,f9,h60,h61,h63]
       ·linarith only[bad,f10,f13,f17,f19_1,f20,f25,f33_1,f5,f6,f9,h52]
      ·obtain f17|f17|f17:=f17
       ·obtain h64|h64:=lt_or_ge x3 4
        ·linarith only[f11_1,f19_1,f25,f31_1,f7,h51,h64]
        ·linarith only[f11,f17,h64]
       ·obtain h65|h65:=lt_or_ge x3 5
        ·linarith only[f11_1,f17,h65]
        ·linarith only[bad,f10,f11,f13,f16,f18_1,f20,f33,f4_1,f6_1,f9,h52,h65]
       ·linarith only[bad,f10,f12,f17,f18_1,f20,f31_1,f33,f4_1,f6_1,f9,h51,h52,h8]
    ·obtain h66|h66:=lt_or_ge xC 2
     ·obtain h67|h67:=lt_or_ge x3 3
      ·obtain h68|h68:=lt_or_ge x6 (-2)
       ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[f18,f19,f25,f31_1,f7,h68]
        ·linarith only[f11_1,f12,f19_1,f31_1,f7,h67,h68,h8]
       ·obtain h69|h69:=lt_or_ge t 1
        ·obtain h70|h70:=lt_or_ge τ 4
         ·linarith only[bad,f10,f12,f13,f15,f18_1,f5,f7,f9,h70,h8]
         ·linarith only[bad,f10,f13,f15,f18_1,f31,f5,f6,f9,h68,h69,h70]
        ·obtain h71|h71:=lt_or_ge x7 1
         ·linarith only[f32_1,h69,h71]
         ·linarith only[bad,f10,f11_1,f12,f15,f18_1,f31,f32,f4_1,f6_1,f9,h67,h68,h71,h8]
      ·linarith only[f11,f16,h66,h67]
     ·obtain h72|h72:=lt_or_ge x5 2
      ·linarith only[bad,f10,f12,f13,f18_1,f30_1,f5,f7,f9,h66,h72,h8]
      ·linarith only[bad,f10,f12,f13,f16,f18_1,f30,f31,f4_1,f9,h51,h72,h8]
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h73|h73:=lt_or_ge x4 0
    ·obtain h74|h74:=lt_or_ge x9 1
     ·linarith only[f12_1,f13,f18,f19,f25,f34,f6,h73,h74]
     ·obtain f21|f21:=f21
      ·linarith only[f19,f21]
      ·obtain h75|h75:=lt_or_ge x8 1
       ·linarith only[f33_1,f34_1,h74,h75]
       ·obtain h76|h76:=lt_or_ge x4 (-1)
        ·obtain h77|h77:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,f18,f21,f32_1,f6,f8,h76,h77]
         ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f32,f4_1,f6_1,f9,h77]
        ·obtain h78|h78:=lt_or_ge x2 2
         ·linarith only[bad,f10,f15,f19_1,f20,f3,f33,f4_1,f6_1,f8,f9,h75,h78]
         ·linarith only[bad,f10,f13,f15,f19,f19_1,f33,f3_1,f6_1,f9,g5,h75,h76,h78]
    ·linarith only[bad,f10,f12,f13,f15,f19,f19_1,f5,f7,f9,h73]
   ·obtain h79|h79:=lt_or_ge x3 1
    ·linarith only[f11_1,f19,h79]
    ·linarith only[bad,f10,f11,f13,f15,f18_1,f20,f4_1,f5,f9,h79]
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h80|h80:=lt_or_ge x4 0
    ·obtain h81|h81:=lt_or_ge x8 1
     ·linarith only[f12_1,f13,f18,f19,f25,f33_1,f6,h80,h81]
     ·linarith only[bad,f10,f13,f15,f19_1,f20,f33,f4_1,f6_1,f8,f9,h81]
    ·linarith only[bad,f10,f12,f13,f15,f19,f19_1,f5,f7,f9,h80]
   ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
 ·obtain h82|h82:=lt_or_ge x7 1
  ·linarith only[f18,f25,f32_1,f6,f7,h82]
  ·obtain h83|h83:=lt_or_ge x4 1
   ·obtain h84|h84:=lt_or_ge x6 (-2)
    ·obtain h85|h85:=lt_or_ge xC 1
     ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[f14,f18,f19,f31_1,f7,h84]
      ·linarith only[f12_1,f14,f16,f19_1,f31_1,h83,h84,h85]
     ·obtain f24|f24|f24|f24:=f24
      ·obtain h86|h86:=lt_or_ge τ 5
       ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[f14,f18,f19,f31_1,f7,h84]
        ·linarith only[f12_1,f14,f19_1,f31_1,h83,h84,h86]
       ·linarith only[f12_1,f14,f24,h83,h86]
      ·linarith only[f24,f25,f7]
      ·linarith only[f14,f18,f24,f31_1,f7,h84]
      ·obtain h87|h87:=lt_or_ge x3 3
       ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[f14,f18,f19,f31_1,f7,h84]
        ·linarith only[f11_1,f12_1,f14,f19_1,f31_1,h83,h84,h87]
       ·obtain h88|h88:=lt_or_ge x5 2
        ·linarith only[f11,f30_1,h87,h88]
        ·linarith only[bad,f10,f12_1,f14,f16,f18_1,f24,f25,f30,f4_1,h83,h88]
    ·obtain h89|h89:=lt_or_ge x10 0
     ·linarith only[f31,f32,f34,g11_1,h82,h84,h89]
     ·obtain h90|h90:=lt_or_ge x8 0
      ·linarith only[f31,f32,f33_1,h82,h84,h90]
      ·obtain f24|f24|f24|f24:=f24
       ·obtain h91|h91:=lt_or_ge x10 1
        ·obtain h92|h92:=lt_or_ge x4 0
         ·linarith only[f12_1,f14,f24,f25_1,h92]
         ·obtain h93|h93:=lt_or_ge x5 1
          ·linarith only[f25_1,f30_1,h93]
          ·linarith only[f12_1,f18_1,f24,f30,f33,f34,g11_1,h83,h90,h91,h93]
        ·linarith only[bad,f10,f14,f15,f18_1,f24,f31,f34_1,f5,f6_1,f9,g11,h84,h91]
       ·linarith only[f24,f25,f7]
       ·obtain h94|h94:=lt_or_ge x2 1
        ·obtain h95|h95:=lt_or_ge x4 0
         ·linarith only[f12_1,f14,f25_1,g3_1,h94,h95]
         ·obtain h96|h96:=lt_or_ge x10 1
          ·obtain h97|h97:=lt_or_ge x5 1
           ·linarith only[f25_1,f30_1,h97]
           ·linarith only[f24,f30,h97]
          ·linarith only[bad,f10,f14,f15,f18_1,f24,f34_1,f4_1,f6_1,f9,g11,g3_1,h94,h96]
        ·linarith only[bad,f10,f14,f15,f18_1,f24,f25,f3_1,f4,f9,h94]
       ·obtain f36|f36|f36|f36|f36|f36|f36|f36|f36:=f36
        ·linarith only[bad,f10,f14,f16,f18_1,f24,f25,f31,f36,f4_1,h84]
        ·obtain h98|h98:=lt_or_ge x2 1
         ·obtain h99|h99:=lt_or_ge x4 0
          ·linarith only[f12_1,f14,f25_1,g3_1,h98,h99]
          ·obtain h100|h100:=lt_or_ge x10 1
           ·obtain h101|h101:=lt_or_ge x5 1
            ·linarith only[f25_1,f30_1,h101]
            ·linarith only[f30,f36,h101]
           ·linarith only[bad,f10,f14,f15,f18_1,f24,f34_1,f36,f4_1,f6_1,g11,g3_1,h100,h98]
         ·linarith only[bad,f10,f14,f15,f18_1,f24,f25,f36,f3_1,f4,h98]
        ·linarith only[bad,f10,f14,f15,f16,f18_1,f24,f25,f36,f4_1]
        ·obtain h102|h102:=lt_or_ge x2 1
         ·obtain h103|h103:=lt_or_ge x10 1
          ·obtain h104|h104:=lt_or_ge x4 0
           ·linarith only[f12_1,f14,f25_1,g3_1,h102,h104]
           ·obtain h105|h105:=lt_or_ge x5 1
            ·linarith only[f25_1,f30_1,h105]
            ·linarith only[f12_1,f18_1,f30,f33,f34,g11_1,g3_1,h102,h103,h105,h83,h90]
          ·linarith only[bad,f10,f14,f15,f18_1,f24,f31,f34_1,f4_1,f6_1,g11,g3_1,h102,h103,h84]
         ·linarith only[bad,f10,f14,f15,f18_1,f24,f25,f33,f36,f3_1,f6_1,h102,h90]
        ·linarith only[bad,f10,f15,f16,f18_1,f24,f25,f33,f36,f4_1,f6_1,h90]
        ·linarith only[bad,f10,f14,f15,f16,f18_1,f24,f25,f36,f4_1]
        ·linarith only[bad,f10,f14,f15,f16,f18_1,f24,f36,f4_1]
        ·obtain h106|h106:=lt_or_ge x2 1
         ·obtain h107|h107:=lt_or_ge x10 1
          ·obtain h108|h108:=lt_or_ge x4 0
           ·linarith only[f12_1,f14,f25_1,g3_1,h106,h108]
           ·obtain h109|h109:=lt_or_ge x5 1
            ·linarith only[f25_1,f30_1,h109]
            ·linarith only[f12_1,f18_1,f30,f33,f36,f6_1,g3_1,h106,h109,h83,h90]
          ·linarith only[bad,f10,f15,f18_1,f24,f25_1,f34_1,f36,f4_1,f6_1,g11,g3_1,h106,h107]
         ·linarith only[bad,f10,f14,f15,f18_1,f24,f25,f33,f36,f6_1,g2,h106,h90]
        ·linarith only[bad,f14,f15,f18_1,f24,f25,f31,f33,f36,f4_1,f6_1,h84,h90]
   ·obtain h110|h110:=lt_or_ge x3 4
    ·obtain h111|h111:=lt_or_ge x5 2
     ·linarith only[bad,f10,f12,f15,f18_1,f25,f30_1,f32,f5,f6_1,f9,h111,h82,h83]
     ·linarith only[f11_1,f30,h110,h111]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f11,f17,h110]
     ·obtain f35|f35|f35|⟨f35,f35_1⟩:=f35
      ·obtain h112|h112:=lt_or_ge x3 5
       ·linarith only[f11_1,f17,h112]
       ·obtain h113|h113:=lt_or_ge x5 3
        ·linarith only[f11,f30_1,h112,h113]
        ·linarith only[bad,f10,f16,f18_1,f25,f30,f32,f35,f5,f6_1,f9,h113,h82]
      ·linarith only[f17,f35]
      ·linarith only[bad,f10,f14,f16,f17,f18_1,f25,f34_1,f35,f4_1,f6_1,f9]
      ·obtain h114|h114:=lt_or_ge x3 5
       ·linarith only[f11_1,f17,h114]
       ·obtain h115|h115:=lt_or_ge x5 3
        ·linarith only[f11,f30_1,h114,h115]
        ·linarith only[bad,f10,f14,f16,f18_1,f25,f30,f32,f5,f6_1,f9,h115,h82]
     ·linarith only[bad,f10,f11,f14,f17,f18_1,f25,f32,f5,f6_1,f9,h110,h82]
theorem bxSfour5k1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  288946*((8*a+20*ρ-8*τ))+1688432*(H)-77637*(y)-1888432*(τ)+2410542*(ucQ76 4 τ)+107903*(i)+426875*(m)-886468*((a%2))+3540920:=by
 have hL:=bxLfour5k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour1 s dv lev)
 linarith only[hL]
theorem bxLfour5k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ) (hh:bpHfour2 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ) :
 0 ≤ 1688432*H+2311568*a+107903*i+426875*m-886468*x1-728414*xA+2410542*xC-77637*y+5778920*ρ-4200000*τ:=by
 obtain ⟨_,_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f25,f26,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f36,f36_1⟩,⟨f37,f37_1⟩,_,_,f112,_,_,_,_,_,_,⟨g2,g2_1⟩,_,⟨_,g4_1⟩,_,_,_,_,_,⟨_,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1688432*H-2311568*a-107903*i-426875*m+886468*x1+728414*xA-2410542*xC+77637*y-5778920*ρ+4200000*τ-1 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f20,f21]
   ·obtain h1|h1:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[f36_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge x9 2
      ·linarith only[bad,f10,f15,f19_1,f20,f21,f26,f36,f4_1,f6_1,f9,g2_1,h2,h3]
      ·obtain h4|h4:=lt_or_ge t 3
       ·linarith only[bad,f10,f13,f15,f18,f20,f21,f26,f6,f9,g2,h3,h4]
       ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f26,f4_1,f6_1,f9,h4]
  ·linarith only[f19,f20]
 ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
  ·obtain h5|h5:=lt_or_ge t 1
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f25_1,f5,f7,f9]
    ·linarith only[f13,f19_1,f6,f7,h5]
   ·obtain h6|h6:=lt_or_ge x6 1
    ·linarith only[f36_1,h5,h6]
    ·obtain h7|h7:=lt_or_ge ρ 2
     ·linarith only[bad,f10,f14,f15,f18_1,f25,f25_1,f36,f5,f6_1,f9,h6,h7]
     ·obtain h8|h8:=lt_or_ge x2 3
      ·obtain h9|h9:=lt_or_ge x5 (-2)
       ·linarith only[bad,f10,f11_1,f15,f25_1,f35_1,f36,f5,f6_1,f7,f9,h6,h7,h8,h9]
       ·linarith only[bad,f10,f15,f18_1,f25,f25_1,f35,f36,f5,f6_1,f9,h6,h7,h9]
      ·obtain h10|h10:=lt_or_ge x4 2
       ·linarith only[f11,f34_1,h10,h8]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f17,f34,h10]
        ·linarith only[bad,f10,f14,f16,f17,f18_1,f25,f25_1,f36,f5,f6_1,f9,h6]
        ·linarith only[bad,f10,f14,f17,f18_1,f25,f25_1,f34,f36,f5,f6_1,f9,h10,h6]
  ·obtain h11|h11:=lt_or_ge x6 1
   ·linarith only[f13,f18,f25,f36_1,f6,h11]
   ·obtain h12|h12:=lt_or_ge x3 1
    ·obtain h13|h13:=lt_or_ge x7 0
     ·linarith only[f12_1,f14,f18,f20,f37_1,f6,h12,h13]
     ·obtain h14|h14:=lt_or_ge a 4
      ·obtain h15|h15:=lt_or_ge τ 4
       ·obtain h16|h16:=lt_or_ge x2 2
        ·obtain h17|h17:=lt_or_ge x4 1
         ·linarith only[bad,f10,f15,f18_1,f20,f25,f26,f34_1,f36,f4_1,f6_1,f9,h11,h17]
         ·linarith only[f11_1,f34,h16,h17]
        ·linarith only[f11,h15,h16]
       ·obtain h18|h18:=lt_or_ge x5 (-1)
        ·obtain h19|h19:=lt_or_ge ρ 1
         ·linarith only[f14,h14,h15,h19]
         ·linarith only[bad,f10,f16,f18_1,f26,f35_1,f37,f4_1,f6_1,f9,h13,h14,h18,h19]
        ·linarith only[f12_1,f18_1,f35,h12,h14,h15,h18]
      ·obtain h20|h20:=lt_or_ge x9 2
       ·linarith only[g10_1,h14,h20]
       ·obtain h21|h21:=lt_or_ge t 3
        ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
         ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f26,f9,g2,h14,h20]
         ·linarith only[f13,f19_1,f6,h14,h21]
        ·obtain h22|h22:=lt_or_ge x6 2
         ·linarith only[f36_1,h21,h22]
         ·obtain h23|h23:=lt_or_ge x7 1
          ·obtain h24|h24:=lt_or_ge x2 3
           ·linarith only[f11_1,f18,f20,f36,f37_1,f6,h14,h22,h23,h24]
           ·linarith only[bad,f10,f11,f12_1,f16,f18_1,f20,f26,f37,f4_1,f6_1,f9,h12,h13,h24]
          ·obtain h25|h25:=lt_or_ge H 1
           ·linarith only[bad,f10,f15,f16,f18_1,f20,f26,f36,f4_1,f6_1,f9,h22,h25]
           ·obtain h26|h26:=lt_or_ge a 7
            ·linarith only[bad,f10,f15,f18_1,f20,f26,f36,f37,f4_1,f6_1,f9,h22,h23,h26]
            ·linarith only[bad,f10,f15,f16,f18_1,f20,f26,f4_1,f9,h25,h26]
    ·obtain h27|h27:=lt_or_ge x4 2
     ·obtain h28|h28:=lt_or_ge x7 0
      ·linarith only[f12,f18,f25,f34_1,f36,f37_1,h11,h12,h27,h28]
      ·linarith only[bad,f10,f12,f15,f18_1,f26,f34_1,f36,f37,f4_1,f6_1,f9,h11,h12,h27,h28]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f17,f34,h27]
      ·obtain h29|h29:=lt_or_ge x2 5
       ·linarith only[f11_1,f17,h29]
       ·obtain h30|h30:=lt_or_ge x4 3
        ·linarith only[f11,f34_1,h29,h30]
        ·obtain h31|h31:=lt_or_ge ρ 5
         ·obtain h32|h32:=lt_or_ge x3 2
          ·linarith only[bad,f10,f14,f16,f18_1,f20,f26,f34,f4_1,f9,g4_1,h30,h32]
          ·obtain h33|h33:=lt_or_ge x5 (-8)
           ·linarith only[bad,f10,f14,f16,f20,f26,f34,f35_1,f4_1,f9,h30,h31,h33]
           ·linarith only[bad,f10,f16,f18_1,f20,f26,f34,f35,f4_1,f9,h30,h31,h33]
         ·obtain h34|h34:=lt_or_ge x3 3
          ·obtain h35|h35:=lt_or_ge x7 (-4)
           ·linarith only[f12_1,f14,f18,f20,f37_1,f6,h34,h35]
           ·linarith only[bad,f10,f13,f16,f18_1,f26,f36,f37,f4_1,f6_1,f9,h11,h31,h35]
          ·linarith only[bad,f10,f12,f16,f18_1,f20,f25,f26,f36,f4_1,f6_1,f9,h11,h34]
      ·linarith only[bad,f10,f17,f18_1,f20,f25,f26,f34,f36,f4_1,f6_1,f9,h11,h27]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·obtain h36|h36:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h36]
    ·obtain h37|h37:=lt_or_ge x6 1
     ·linarith only[f36_1,h36,h37]
     ·obtain h38|h38:=lt_or_ge x9 2
      ·linarith only[bad,f10,f15,f19,f19_1,f21,f26,f36,f4_1,f6_1,f9,g2_1,h37,h38]
      ·obtain h39|h39:=lt_or_ge t 3
       ·linarith only[bad,f10,f13,f15,f18,f19,f21,f26,f6,f9,g2,h38,h39]
       ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f26,f4_1,f6_1,f9,h39]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f26,f4_1,f5,f9]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·obtain h40|h40:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h40]
    ·obtain h41|h41:=lt_or_ge x6 1
     ·linarith only[f36_1,h40,h41]
     ·linarith only[bad,f10,f112,f13,f15,f19_1,f20,f26,f36,f4_1,f6_1,f9,h41]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f26,f4_1,f5,f9]
theorem bxSfour5k2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  288946*((8*a+20*ρ-8*τ))+1688432*(H)-77637*(y)-1888432*(τ)+2410542*(ucQ76 4 τ)+107903*(i)+426875*(m)-886468*((a%2))-728414*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bxLfour5k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour2 s dv lev)
 linarith only[hL]
theorem bxLfour5k3 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHfour3 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 1688432*H+2311568*a+107903*i+426875*m-886468*x1+2410542*xC-77637*y+5778920*ρ-4200000*τ-393693:=by
 obtain ⟨_,_,_,_,_,⟨f6,f6_1⟩,_,f9,f10,_,f13,f14,f15,f16,_,⟨f18,f18_1⟩,_,⟨f21,f21_1⟩,_,_,⟨f25,f25_1⟩,⟨f26,f26_1⟩,_,_,_,_,_,_,_,_,⟨g2,_⟩,_,_,_,_,_,_,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1688432*H-2311568*a-107903*i-426875*m+886468*x1-2410542*xC+77637*y-5778920*ρ+4200000*τ+393692 := by clear * - bad0;omega
 obtain h1|h1:=lt_or_ge x5 1
 ·linarith only[f13,f18,f21,f25_1,f6,h1]
 ·obtain h2|h2:=lt_or_ge x6 0
  ·obtain h3|h3:=lt_or_ge ρ 3
   ·linarith only[f14,f18,f21_1,f25,f26_1,h1,h2,h3]
   ·linarith only[bad,f10,f14,f16,f18_1,f21_1,f25,f6_1,f9,g2,g9_1,h1,h3]
  ·linarith only[bad,f10,f14,f15,f18_1,f21_1,f25,f26,f6_1,f9,g2,g9_1,h1,h2]
theorem bxSfour5k3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  288946*((8*a+20*ρ-8*τ))+1688432*(H)-77637*(y)-1888432*(τ)+2410542*(ucQ76 4 τ)+107903*(i)+426875*(m)-886468*((a%2))-393693:=by
 have hL:=bxLfour5k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour3 s dv lev)
 linarith only[hL]
theorem bxLfour5k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) (gFourCase79:((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ -a+3) ∨ (0 ≤ a-5) ∨ (0 ≤ -ρ-1) ∨ (0 ≤ ρ-1) ∨ (0 ≤ -H+3) ∨ (0 ≤ H-5))) :
 0 ≤ 1688432*H+2311568*a+107903*i+426875*m-886468*x1+2410542*xC-77637*y+5778920*ρ-4200000*τ:=by
 obtain ⟨_,_,_,_,⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,_,_,f30,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f111,_⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,_,⟨g3,g3_1⟩,_,_,_,_,_,_,⟨g10,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1688432*H-2311568*a-107903*i-426875*m+886468*x1-2410542*xC+77637*y-5778920*ρ+4200000*τ-1 := by clear * - bad0;omega
 obtain f30|f30|f30:=f30
 ·obtain h1|h1:=lt_or_ge x8 (-1)
  ·obtain h2|h2:=lt_or_ge x3 3
   ·linarith only[f11_1,f13,f14,f18,f35_1,f6,f7,h1,h2]
   ·obtain h3|h3:=lt_or_ge x5 2
    ·linarith only[f11,f32_1,h2,h3]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f17,f32,h3]
     ·obtain h4|h4:=lt_or_ge x3 5
      ·linarith only[f11_1,f17,h4]
      ·obtain h5|h5:=lt_or_ge x5 3
       ·linarith only[f11,f32_1,h4,h5]
       ·obtain h6|h6:=lt_or_ge x4 3
        ·obtain h7|h7:=lt_or_ge x6 (-9)
         ·obtain h8|h8:=lt_or_ge xC 9
          ·linarith only[f14,f16,f18,f33_1,f7,h7,h8]
          ·obtain h9|h9:=lt_or_ge x3 7
           ·linarith only[f11_1,f14,f18,f33_1,f7,h7,h9]
           ·obtain h10|h10:=lt_or_ge x5 4
            ·linarith only[f11,f32_1,h10,h9]
            ·linarith only[bad,f10,f12_1,f14,f16,f18,f30,f32,f4_1,f9,h10,h6]
         ·obtain f19|f19:=f19
          ·linarith only[f17,f19]
          ·obtain h11|h11:=lt_or_ge a 2
           ·obtain h12|h12:=lt_or_ge t 1
            ·linarith only[f12_1,f13,f32,f33,f6,h12,h5,h6,h7]
            ·linarith only[bad,f10,f16,f19,f32,f33,f5,f6_1,f9,h11,h12,h5,h7]
           ·obtain h13|h13:=lt_or_ge x2 1
            ·linarith only[g3_1,h11,h13]
            ·obtain h14|h14:=lt_or_ge x7 1
             ·linarith only[f13,f18,f34_1,f6,h11,h14]
             ·obtain h15|h15:=lt_or_ge x6 (-8)
              ·linarith only[bad,f10,f16,f18,f30,f33_1,f34,f3_1,f4,f6_1,f9,h13,h14,h15]
              ·linarith only[bad,f10,f13,f16,f19,f30,f32,f33,f4_1,f9,h15,h5]
        ·obtain h16|h16:=lt_or_ge x3 8
         ·obtain f19|f19:=f19
          ·linarith only[f17,f19]
          ·obtain h17|h17:=lt_or_ge x5 4
           ·linarith only[bad,f10,f12,f13,f16,f19,f4,f5,f9,gdv,h17,h6]
           ·linarith only[f11_1,f32,h16,h17]
         ·obtain h18|h18:=lt_or_ge x9 2
          ·linarith only[f11,f16,gC,h16,h18]
          ·linarith only[bad,f10,f13,f16,f18,f30,f5,f7,f9,gC_1,h18]
     ·linarith only[bad,f10,f13,f17,f18,f30,f32,f5,f7,f9,h3]
  ·obtain f19|f19:=f19
   ·linarith only[bad,f10,f13,f15,f18,f19,f30,f5,f7,f9]
   ·obtain h19|h19:=lt_or_ge x6 (-2)
    ·obtain h20|h20:=lt_or_ge x2 1
     ·obtain h21|h21:=lt_or_ge x4 1
      ·linarith only[f12_1,f14,f18,f33_1,g3_1,h19,h20,h21]
      ·linarith only[bad,f10,f12,f16,f19,f33_1,f35,f4_1,f6_1,f9,g3_1,h1,h19,h20,h21]
     ·obtain h22|h22:=lt_or_ge x4 1
      ·obtain h23|h23:=lt_or_ge xC 1
       ·linarith only[f14,f16,f18,f33_1,g3,h19,h20,h23]
       ·obtain h24|h24:=lt_or_ge x3 3
        ·linarith only[f11_1,f14,f18,f33_1,g3,h19,h20,h24]
        ·obtain h25|h25:=lt_or_ge x5 2
         ·linarith only[f11,f32_1,h24,h25]
         ·linarith only[bad,f10,f12_1,f16,f18,f30,f32,f35,f4_1,f6_1,f9,h1,h22,h25]
      ·obtain h26|h26:=lt_or_ge x2 2
       ·obtain h27|h27:=lt_or_ge xC 2
        ·linarith only[bad,f10,f12,f16,f19,f33_1,f35,f3_1,f6_1,f9,h1,h19,h20,h22,h27]
        ·linarith only[bad,f10,f12,f19,f33_1,f35,f3_1,f6_1,f9,g3_1,h1,h19,h22,h26,h27]
       ·linarith only[bad,f10,f12,f13,f16,f19,f35,f3_1,f4,f6_1,f9,h1,h22,h26]
    ·obtain h28|h28:=lt_or_ge x3 2
     ·obtain h29|h29:=lt_or_ge x5 1
      ·linarith only[bad,f10,f13,f14,f15,f18,f30,f5,f9,gdv,h29]
      ·linarith only[f11_1,f32,h28,h29]
     ·obtain h30|h30:=lt_or_ge x4 1
      ·obtain h31|h31:=lt_or_ge t 2
       ·linarith only[f11,f12_1,f13,f33,f6,h19,h28,h30,h31]
       ·obtain h32|h32:=lt_or_ge x8 0
        ·linarith only[f33,f35_1,h19,h31,h32]
        ·obtain h33|h33:=lt_or_ge t 3
         ·linarith only[f11,f12_1,f13,f35,f6,h28,h30,h32,h33]
         ·obtain h34|h34:=lt_or_ge x6 (-1)
          ·obtain gFourCase79|gFourCase79|gFourCase79|gFourCase79|gFourCase79|gFourCase79|gFourCase79|gFourCase79:=gFourCase79
           ·linarith only[f11,gFourCase79,h28]
           ·obtain h35|h35:=lt_or_ge x3 3
            ·linarith only[f11_1,gFourCase79,h35]
            ·linarith only[bad,f10,f11,f16,f19,f30,f33_1,f35,f4_1,f6_1,f9,h32,h34,h35]
           ·linarith only[bad,f10,f11,f16,f19,f33,f35,f4_1,f6_1,f9,gFourCase79,h19,h28,h32]
           ·obtain h36|h36:=lt_or_ge x4 0
            ·linarith only[bad,f10,f12_1,f14,f16,f18,f30,f33_1,f4_1,f9,h34,h36]
            ·obtain h37|h37:=lt_or_ge xC 1
             ·linarith only[f12,f16,f18,f33_1,gFourCase79,h34,h36,h37]
             ·obtain h38|h38:=lt_or_ge x3 3
              ·linarith only[f11_1,f12,f18,f33_1,gFourCase79,h34,h36,h38]
              ·linarith only[bad,f10,f11,f16,f19,f30,f33_1,f35,f4_1,f6_1,f9,h32,h34,h38]
           ·linarith only[bad,f10,f14,f16,f18,f30,f33_1,f4_1,f9,gFourCase79,h34]
           ·linarith only[bad,f10,f13,f16,f19,f33_1,f35,f4_1,f6_1,f9,gFourCase79,h32,h34]
           ·obtain h39|h39:=lt_or_ge x4 0
            ·linarith only[f12_1,f18,f30,f33_1,gFourCase79,h34,h39]
            ·obtain h40|h40:=lt_or_ge xC 1
             ·linarith only[f16,f18,f30,f33_1,f35,f6_1,gFourCase79,h32,h34,h40]
             ·obtain h41|h41:=lt_or_ge x3 3
              ·linarith only[f11_1,f18,f30,f33_1,f35,f6_1,gFourCase79,h32,h34,h41]
              ·linarith only[bad,f10,f11,f16,f19,f30,f33_1,f35,f4_1,f6_1,f9,h32,h34,h41]
           ·linarith only[bad,f10,f11,f14,f16,f19,f4_1,f9,gFourCase79,h28]
          ·obtain h42|h42:=lt_or_ge x7 2
           ·linarith only[f34_1,h33,h42]
           ·obtain h43|h43:=lt_or_ge x2 3
            ·linarith only[bad,f10,f11,f16,f19,f33,f34,f4_1,f6_1,f9,g3_1,h28,h34,h42,h43]
            ·linarith only[bad,f10,f11,f16,f18,f30,f34,f3_1,f4_1,f6_1,f9,h28,h42,h43]
      ·obtain h44|h44:=lt_or_ge x2 1
       ·linarith only[bad,f10,f11,f13,f16,f19,f33,f4_1,f9,g3_1,h19,h28,h44]
       ·obtain h45|h45:=lt_or_ge x7 1
        ·linarith only[f13,f18,f34_1,f6,g3,h44,h45]
        ·linarith only[bad,f10,f12,f13,f16,f19,f33,f34,f4_1,f6_1,f9,h19,h30,h45]
 ·obtain f19|f19:=f19
  ·obtain h46|h46:=lt_or_ge x7 1
   ·linarith only[bad,f10,f111,f13,f14,f15,f18,f19,f34_1,f5,f9,h46]
   ·obtain h47|h47:=lt_or_ge x4 0
    ·obtain h48|h48:=lt_or_ge x6 2
     ·linarith only[f12_1,f18,f30,f33_1,f34,f6_1,f8,h46,h47,h48]
     ·obtain h49|h49:=lt_or_ge x7 2
      ·linarith only[f12_1,f13,f33,f34_1,f6,f8,h47,h48,h49]
      ·linarith only[bad,f10,f13,f15,f18_1,f30,f34,f4_1,f6_1,f8,f9,h49]
    ·linarith only[bad,f10,f12,f15,f18_1,f19,f34,f4_1,f5,f6_1,f9,h46,h47]
  ·obtain h50|h50:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f18,f30,f5,f6,f9,h50]
   ·obtain h51|h51:=lt_or_ge x2 1
    ·linarith only[bad,f10,f15,f19,f30,f4_1,f6_1,f8,f9,g3_1,h50,h51]
    ·obtain h52|h52:=lt_or_ge t 2
     ·linarith only[bad,f10,f13,f15,f19,f30,f3_1,f6,f9,g10,gC,h51,h52]
     ·linarith only[bad,f10,f13,f15,f19,f30,f4_1,f6_1,f8,f9,h52]
 ·obtain f19|f19:=f19
  ·obtain h53|h53:=lt_or_ge x7 1
   ·linarith only[bad,f10,f111,f13,f14,f15,f18,f19,f34_1,f5,f9,h53]
   ·linarith only[bad,f10,f13,f15,f18_1,f30,f34,f4_1,f6_1,f8,f9,h53]
  ·obtain h54|h54:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f30,f5,f6,f9,g10,gC,h54]
   ·linarith only[bad,f10,f13,f15,f19,f30,f4_1,f6_1,f9,g10,gC,h54]
theorem bxSfour5k4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  288946*((8*a+20*ρ-8*τ))+1688432*(H)-77637*(y)-1888432*(τ)+2410542*(ucQ76 4 τ)+107903*(i)+426875*(m)-886468*((a%2))+0:=by
 have ex79 : ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ -a+3) ∨ (0 ≤ a-5) ∨ (0 ≤ -ρ-1) ∨ (0 ≤ ρ-1) ∨ (0 ≤ -H+3) ∨ (0 ≤ H-5)) := by
  by_contra! h79
  exact s.noFour79 rfl (by omega) (by omega) (by omega) (by omega) (by omega) lev.2
 have hL:=bxLfour5k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour4 s dv lev) ex79
 linarith only[hL]
theorem bxCfour5 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 uik76 ⟨288946,1688432,0,-77637,-1888432,2410542,0⟩ bxRfour5 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=bxSfour5k0 s dv jl
  norm_num [bxRfour5,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSfour5k1 s dv jl
  norm_num [bxRfour5,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSfour5k2 s dv jl
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bxRfour5,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bxSfour5k3 s dv jl
  norm_num [bxRfour5,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSfour5k4 s dv jl
  norm_num [bxRfour5,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bxEfour5 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1) (sc:S≤2097152+8*U)
 (paid:bxRfour5.total
  ((⟨288946,1688432,0,-77637,-1888432,2410542,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bxRfour5
   4200000 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bxRfour5,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
