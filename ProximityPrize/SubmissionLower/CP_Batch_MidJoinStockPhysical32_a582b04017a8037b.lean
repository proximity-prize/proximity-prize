import ProximityPrize.SubmissionLower.CP_MidJoinStockWindow
set_option Elab.async false

-- merge9 module CP_Batch_MidJoinStockPhysical0_2505746063b0bc71
section Merged_CP_Batch_MidJoinStockPhysical0_2505746063b0bc71

/- Transported from Checkpoint.MidJoinStockPhysical0. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src1862 : Request := ⟨⟨⟨1750,2442,527,84533⟩,161065121873920,975196209190⟩,0,2,1,256983,1⟩

theorem cover1862 : Cover (Triangular src1862) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1863 : Request := ⟨⟨⟨1750,2442,527,89172⟩,161065121873920,975196209190⟩,1,2,1,256983,1⟩

theorem cover1863 : Cover (Triangular src1863) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1864 : Request := ⟨⟨⟨1750,2442,527,94349⟩,161065121873920,975196209190⟩,2,2,1,256983,1⟩

theorem cover1864 : Cover (Triangular src1864) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1865 : Request := ⟨⟨⟨2100,2930,622,105447⟩,274699477319680,1994139134137⟩,3,2,1,256983,1⟩

theorem cover1865 : Cover (Triangular src1865) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1866 : Request := ⟨⟨⟨2100,2930,632,110668⟩,278060332482560,2019119590628⟩,4,2,1,256983,1⟩

theorem cover1866 : Cover (Triangular src1866) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1867 : Request := ⟨⟨⟨2100,2930,632,122234⟩,278060332482560,2019119590628⟩,6,2,1,256983,1⟩

theorem cover1867 : Cover (Triangular src1867) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1868 : Request := ⟨⟨⟨2600,3628,783,152484⟩,527755772952576,4745819470168⟩,10,2,1,256983,1⟩

theorem cover1868 : Cover (Triangular src1868) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1869 : Request := ⟨⟨⟨3200,4465,963,161404⟩,983050615259136,10877088344236⟩,10,2,1,256983,1⟩

theorem cover1869 : Cover (Triangular src1869) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1870 : Request := ⟨⟨⟨3200,4465,947,177211⟩,970564165959680,10735676910569⟩,13,2,1,256983,1⟩

theorem cover1870 : Cover (Triangular src1870) 2579 2433 [2435, 2442, 2461, 2511, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1871 : Request := ⟨⟨⟨3950,5512,1189,191357⟩,1848744952463360,25255771038451⟩,13,2,1,256983,1⟩

theorem cover1871 : Cover (Triangular src1871) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1872 : Request := ⟨⟨⟨3950,5512,1189,205621⟩,1848744952463360,25255771038451⟩,16,2,1,256983,1⟩

theorem cover1872 : Cover (Triangular src1872) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1873 : Request := ⟨⟨⟨1750,2442,518,80507⟩,158964379549696,962176592398⟩,0,2,1,256983,2⟩

theorem cover1873 : Cover (Triangular src1873) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1874 : Request := ⟨⟨⟨1750,2442,518,84897⟩,158964379549696,962176592398⟩,1,2,1,256983,2⟩

theorem cover1874 : Cover (Triangular src1874) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1875 : Request := ⟨⟨⟨1750,2442,518,89793⟩,158964379549696,962176592398⟩,2,2,1,256983,2⟩

theorem cover1875 : Cover (Triangular src1875) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1876 : Request := ⟨⟨⟨1750,2442,527,95498⟩,161065121873920,975196209190⟩,3,2,1,256983,2⟩

theorem cover1876 : Cover (Triangular src1876) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1877 : Request := ⟨⟨⟨1750,2442,527,101769⟩,161065121873920,975196209190⟩,4,2,1,256983,2⟩

theorem cover1877 : Cover (Triangular src1877) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1878 : Request := ⟨⟨⟨2100,2930,622,116384⟩,274699477319680,1994139134137⟩,6,2,1,256983,2⟩

theorem cover1878 : Cover (Triangular src1878) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1879 : Request := ⟨⟨⟨2600,3628,783,133992⟩,527755772952576,4745819470168⟩,8,2,1,256983,2⟩

theorem cover1879 : Cover (Triangular src1879) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1880 : Request := ⟨⟨⟨3200,4465,947,154190⟩,970564165959680,10735676910569⟩,10,2,1,256983,2⟩

theorem cover1880 : Cover (Triangular src1880) 2579 2433 [2435, 2442, 2461, 2511, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1881 : Request := ⟨⟨⟨3200,4465,963,168969⟩,983050615259136,10877088344236⟩,13,2,1,256983,2⟩

theorem cover1881 : Cover (Triangular src1881) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1882 : Request := ⟨⟨⟨3950,5512,1169,196413⟩,1824966114017280,24923274283249⟩,16,2,1,256983,2⟩

theorem cover1882 : Cover (Triangular src1882) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1883 : Request := ⟨⟨⟨4800,6698,1421,230893⟩,3274891856707584,54342858960622⟩,20,2,1,256983,2⟩

theorem cover1883 : Cover (Triangular src1883) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1884 : Request := ⟨⟨⟨1450,2023,436,71151⟩,91566841790464,459151377566⟩,0,2,1,256983,3⟩

theorem cover1884 : Cover (Triangular src1884) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1885 : Request := ⟨⟨⟨1450,2023,429,76671⟩,90444517867520,453391020534⟩,1,2,1,256983,3⟩

theorem cover1885 : Cover (Triangular src1885) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1886 : Request := ⟨⟨⟨1450,2023,436,82785⟩,91566841790464,459151377566⟩,2,2,1,256983,3⟩

theorem cover1886 : Cover (Triangular src1886) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1887 : Request := ⟨⟨⟨1750,2442,527,96810⟩,161065121873920,975196209190⟩,4,2,1,256983,3⟩

theorem cover1887 : Cover (Triangular src1887) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1888 : Request := ⟨⟨⟨2100,2930,622,110901⟩,274699477319680,1994139134137⟩,6,2,1,256983,3⟩

theorem cover1888 : Cover (Triangular src1888) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1889 : Request := ⟨⟨⟨2600,3628,770,127531⟩,521059839508480,4684185417862⟩,8,2,1,256983,3⟩

theorem cover1889 : Cover (Triangular src1889) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1890 : Request := ⟨⟨⟨2600,3628,783,138308⟩,527755772952576,4745819470168⟩,10,2,1,256983,3⟩

theorem cover1890 : Cover (Triangular src1890) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1891 : Request := ⟨⟨⟨3200,4465,963,146435⟩,983050615259136,10877088344236⟩,10,2,1,256983,3⟩

theorem cover1891 : Cover (Triangular src1891) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1892 : Request := ⟨⟨⟨3950,5512,1189,173616⟩,1848744952463360,25255771038451⟩,13,2,1,256983,3⟩

theorem cover1892 : Cover (Triangular src1892) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1893 : Request := ⟨⟨⟨4800,6698,1421,220056⟩,3274891856707584,54342858960622⟩,20,2,1,256983,3⟩

theorem cover1893 : Cover (Triangular src1893) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1894 : Request := ⟨⟨⟨1750,2442,527,72776⟩,161065121873920,975196209190⟩,0,2,1,256983,4⟩

theorem cover1894 : Cover (Triangular src1894) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1895 : Request := ⟨⟨⟨1750,2442,527,76764⟩,161065121873920,975196209190⟩,1,2,1,256983,4⟩

theorem cover1895 : Cover (Triangular src1895) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1896 : Request := ⟨⟨⟨1750,2442,527,81214⟩,161065121873920,975196209190⟩,2,2,1,256983,4⟩

theorem cover1896 : Cover (Triangular src1896) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical1. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src1897 : Request := ⟨⟨⟨2100,2930,632,90984⟩,278060332482560,2019119590628⟩,3,2,1,256983,4⟩

theorem cover1897 : Cover (Triangular src1897) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1898 : Request := ⟨⟨⟨2100,2930,632,95283⟩,278060332482560,2019119590628⟩,4,2,1,256983,4⟩

theorem cover1898 : Cover (Triangular src1898) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1899 : Request := ⟨⟨⟨2600,3628,770,112503⟩,521059839508480,4684185417862⟩,6,2,1,256983,4⟩

theorem cover1899 : Cover (Triangular src1899) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1900 : Request := ⟨⟨⟨2600,3628,783,120981⟩,527755772952576,4745819470168⟩,8,2,1,256983,4⟩

theorem cover1900 : Cover (Triangular src1900) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1901 : Request := ⟨⟨⟨3200,4465,947,139746⟩,970564165959680,10735676910569⟩,10,2,1,256983,4⟩

theorem cover1901 : Cover (Triangular src1901) 2579 2433 [2435, 2442, 2461, 2511, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1902 : Request := ⟨⟨⟨2600,3628,783,150429⟩,527755772952576,4745819470168⟩,13,2,1,256983,4⟩

theorem cover1902 : Cover (Triangular src1902) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1903 : Request := ⟨⟨⟨3950,5512,1169,165716⟩,1824966114017280,24923274283249⟩,13,2,1,256983,4⟩

theorem cover1903 : Cover (Triangular src1903) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1904 : Request := ⟨⟨⟨4800,6698,1445,208204⟩,3317023033262080,55058665830093⟩,20,2,1,256983,4⟩

theorem cover1904 : Cover (Triangular src1904) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1905 : Request := ⟨⟨⟨1450,2023,436,63929⟩,91566841790464,459151377566⟩,0,2,1,256983,5⟩

theorem cover1905 : Cover (Triangular src1905) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1906 : Request := ⟨⟨⟨1750,2442,518,72978⟩,158964379549696,962176592398⟩,1,2,1,256983,5⟩

theorem cover1906 : Cover (Triangular src1906) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1907 : Request := ⟨⟨⟨2100,2930,622,86538⟩,274699477319680,1994139134137⟩,3,2,1,256983,5⟩

theorem cover1907 : Cover (Triangular src1907) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1908 : Request := ⟨⟨⟨2600,3628,770,115018⟩,521059839508480,4684185417862⟩,8,2,1,256983,5⟩

theorem cover1908 : Cover (Triangular src1908) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1909 : Request := ⟨⟨⟨3200,4465,963,144443⟩,983050615259136,10877088344236⟩,13,2,1,256983,5⟩

theorem cover1909 : Cover (Triangular src1909) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1910 : Request := ⟨⟨⟨3200,4465,963,160083⟩,983050615259136,10877088344236⟩,16,2,1,256983,5⟩

theorem cover1910 : Cover (Triangular src1910) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1911 : Request := ⟨⟨⟨3950,5512,1169,168880⟩,1824966114017280,24923274283249⟩,16,2,1,256983,5⟩

theorem cover1911 : Cover (Triangular src1911) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1912 : Request := ⟨⟨⟨4800,6698,1421,198523⟩,3274891856707584,54342858960622⟩,20,2,1,256983,5⟩

theorem cover1912 : Cover (Triangular src1912) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1913 : Request := ⟨⟨⟨5700,7954,1716,231542⟩,5553838907981824,109473260530676⟩,25,2,1,256983,5⟩

theorem cover1913 : Cover (Triangular src1913) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1914 : Request := ⟨⟨⟨1750,2442,527,65035⟩,161065121873920,975196209190⟩,0,2,1,256983,6⟩

theorem cover1914 : Cover (Triangular src1914) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1915 : Request := ⟨⟨⟨1750,2442,527,68589⟩,161065121873920,975196209190⟩,1,2,1,256983,6⟩

theorem cover1915 : Cover (Triangular src1915) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1916 : Request := ⟨⟨⟨1750,2442,527,72556⟩,161065121873920,975196209190⟩,2,2,1,256983,6⟩

theorem cover1916 : Cover (Triangular src1916) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1917 : Request := ⟨⟨⟨2100,2930,632,85142⟩,278060332482560,2019119590628⟩,4,2,1,256983,6⟩

theorem cover1917 : Cover (Triangular src1917) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1918 : Request := ⟨⟨⟨2100,2930,632,94008⟩,278060332482560,2019119590628⟩,6,2,1,256983,6⟩

theorem cover1918 : Cover (Triangular src1918) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1919 : Request := ⟨⟨⟨2600,3628,783,100262⟩,527755772952576,4745819470168⟩,6,2,1,256983,6⟩

theorem cover1919 : Cover (Triangular src1919) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1920 : Request := ⟨⟨⟨2600,3628,770,108808⟩,521059839508480,4684185417862⟩,8,2,1,256983,6⟩

theorem cover1920 : Cover (Triangular src1920) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1921 : Request := ⟨⟨⟨3200,4465,963,124232⟩,983050615259136,10877088344236⟩,10,2,1,256983,6⟩

theorem cover1921 : Cover (Triangular src1921) 2579 2433 [2434, 2439, 2452, 2486, 2576, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1922 : Request := ⟨⟨⟨3950,5512,1189,147314⟩,1848744952463360,25255771038451⟩,13,2,1,256983,6⟩

theorem cover1922 : Cover (Triangular src1922) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1923 : Request := ⟨⟨⟨3950,5512,1189,158250⟩,1848744952463360,25255771038451⟩,16,2,1,256983,6⟩

theorem cover1923 : Cover (Triangular src1923) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1924 : Request := ⟨⟨⟨4800,6698,1445,186092⟩,3317023033262080,55058665830093⟩,20,2,1,256983,6⟩

theorem cover1924 : Cover (Triangular src1924) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1925 : Request := ⟨⟨⟨1450,2023,436,56786⟩,91566841790464,459151377566⟩,0,2,1,256983,7⟩

theorem cover1925 : Cover (Triangular src1925) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1926 : Request := ⟨⟨⟨1750,2442,518,65138⟩,158964379549696,962176592398⟩,1,2,1,256983,7⟩

theorem cover1926 : Cover (Triangular src1926) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1927 : Request := ⟨⟨⟨2100,2930,632,73233⟩,278060332482560,2019119590628⟩,2,2,1,256983,7⟩

theorem cover1927 : Cover (Triangular src1927) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1928 : Request := ⟨⟨⟨2100,2930,622,77230⟩,274699477319680,1994139134137⟩,3,2,1,256983,7⟩

theorem cover1928 : Cover (Triangular src1928) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1929 : Request := ⟨⟨⟨1750,2442,527,77183⟩,161065121873920,975196209190⟩,4,2,1,256983,7⟩

theorem cover1929 : Cover (Triangular src1929) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1930 : Request := ⟨⟨⟨2100,2930,622,80845⟩,274699477319680,1994139134137⟩,4,2,1,256983,7⟩

theorem cover1930 : Cover (Triangular src1930) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1931 : Request := ⟨⟨⟨2600,3628,783,101705⟩,527755772952576,4745819470168⟩,8,2,1,256983,7⟩

theorem cover1931 : Cover (Triangular src1931) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical2. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src1932 : Request := ⟨⟨⟨3200,4465,947,118354⟩,970564165959680,10735676910569⟩,10,2,1,256983,7⟩

theorem cover1932 : Cover (Triangular src1932) 2579 2433 [2435, 2442, 2461, 2511, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1933 : Request := ⟨⟨⟨3200,4465,963,128301⟩,983050615259136,10877088344236⟩,13,2,1,256983,7⟩

theorem cover1933 : Cover (Triangular src1933) 2579 2433 [2434, 2439, 2452, 2486, 2576, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1934 : Request := ⟨⟨⟨4800,6698,1421,177233⟩,3274891856707584,54342858960622⟩,20,2,1,256983,7⟩

theorem cover1934 : Cover (Triangular src1934) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1935 : Request := ⟨⟨⟨5700,7954,1716,205746⟩,5553838907981824,109473260530676⟩,25,2,1,256983,7⟩

theorem cover1935 : Cover (Triangular src1935) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1936 : Request := ⟨⟨⟨1750,2442,527,57407⟩,161065121873920,975196209190⟩,0,2,1,256983,8⟩

theorem cover1936 : Cover (Triangular src1936) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1937 : Request := ⟨⟨⟨1750,2442,527,60527⟩,161065121873920,975196209190⟩,1,2,1,256983,8⟩

theorem cover1937 : Cover (Triangular src1937) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1938 : Request := ⟨⟨⟨1750,2442,527,64010⟩,161065121873920,975196209190⟩,2,2,1,256983,8⟩

theorem cover1938 : Cover (Triangular src1938) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1939 : Request := ⟨⟨⟨2100,2930,632,75137⟩,278060332482560,2019119590628⟩,4,2,1,256983,8⟩

theorem cover1939 : Cover (Triangular src1939) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1940 : Request := ⟨⟨⟨2100,2930,632,82923⟩,278060332482560,2019119590628⟩,6,2,1,256983,8⟩

theorem cover1940 : Cover (Triangular src1940) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1941 : Request := ⟨⟨⟨2600,3628,783,88494⟩,527755772952576,4745819470168⟩,6,2,1,256983,8⟩

theorem cover1941 : Cover (Triangular src1941) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1942 : Request := ⟨⟨⟨2600,3628,783,103412⟩,527755772952576,4745819470168⟩,10,2,1,256983,8⟩

theorem cover1942 : Cover (Triangular src1942) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1943 : Request := ⟨⟨⟨3200,4465,963,109676⟩,983050615259136,10877088344236⟩,10,2,1,256983,8⟩

theorem cover1943 : Cover (Triangular src1943) 2579 2433 [2434, 2439, 2452, 2486, 2576, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1944 : Request := ⟨⟨⟨3950,5512,1189,130082⟩,1848744952463360,25255771038451⟩,13,2,1,256983,8⟩

theorem cover1944 : Cover (Triangular src1944) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1945 : Request := ⟨⟨⟨3950,5512,1189,139688⟩,1848744952463360,25255771038451⟩,16,2,1,256983,8⟩

theorem cover1945 : Cover (Triangular src1945) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1946 : Request := ⟨⟨⟨4800,6698,1445,164289⟩,3317023033262080,55058665830093⟩,20,2,1,256983,8⟩

theorem cover1946 : Cover (Triangular src1946) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1947 : Request := ⟨⟨⟨1450,2023,436,49755⟩,91566841790464,459151377566⟩,0,2,1,256983,9⟩

theorem cover1947 : Cover (Triangular src1947) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1948 : Request := ⟨⟨⟨1750,2442,518,57422⟩,158964379549696,962176592398⟩,1,2,1,256983,9⟩

theorem cover1948 : Cover (Triangular src1948) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1949 : Request := ⟨⟨⟨2100,2930,632,64210⟩,278060332482560,2019119590628⟩,2,2,1,256983,9⟩

theorem cover1949 : Cover (Triangular src1949) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1950 : Request := ⟨⟨⟨2100,2930,632,67071⟩,278060332482560,2019119590628⟩,3,2,1,256983,9⟩

theorem cover1950 : Cover (Triangular src1950) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1951 : Request := ⟨⟨⟨1750,2442,527,67554⟩,161065121873920,975196209190⟩,4,2,1,256983,9⟩

theorem cover1951 : Cover (Triangular src1951) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1952 : Request := ⟨⟨⟨2100,2930,622,71237⟩,274699477319680,1994139134137⟩,4,2,1,256983,9⟩

theorem cover1952 : Cover (Triangular src1952) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1953 : Request := ⟨⟨⟨2600,3628,783,89093⟩,527755772952576,4745819470168⟩,8,2,1,256983,9⟩

theorem cover1953 : Cover (Triangular src1953) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1954 : Request := ⟨⟨⟨3200,4465,947,104362⟩,970564165959680,10735676910569⟩,10,2,1,256983,9⟩

theorem cover1954 : Cover (Triangular src1954) 2579 2433 [2435, 2442, 2461, 2511, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1955 : Request := ⟨⟨⟨3200,4465,963,112405⟩,983050615259136,10877088344236⟩,13,2,1,256983,9⟩

theorem cover1955 : Cover (Triangular src1955) 2579 2433 [2434, 2439, 2452, 2486, 2576, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1956 : Request := ⟨⟨⟨3200,4465,963,124459⟩,983050615259136,10877088344236⟩,16,2,1,256983,9⟩

theorem cover1956 : Cover (Triangular src1956) 2579 2433 [2434, 2439, 2452, 2486, 2576, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1957 : Request := ⟨⟨⟨4800,6698,1421,156282⟩,3274891856707584,54342858960622⟩,20,2,1,256983,9⟩

theorem cover1957 : Cover (Triangular src1957) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1958 : Request := ⟨⟨⟨1750,2442,527,49942⟩,161065121873920,975196209190⟩,0,2,1,256983,10⟩

theorem cover1958 : Cover (Triangular src1958) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1959 : Request := ⟨⟨⟨1750,2442,527,52629⟩,161065121873920,975196209190⟩,1,2,1,256983,10⟩

theorem cover1959 : Cover (Triangular src1959) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1960 : Request := ⟨⟨⟨1750,2442,527,55629⟩,161065121873920,975196209190⟩,2,2,1,256983,10⟩

theorem cover1960 : Cover (Triangular src1960) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1961 : Request := ⟨⟨⟨2100,2930,632,65328⟩,278060332482560,2019119590628⟩,4,2,1,256983,10⟩

theorem cover1961 : Cover (Triangular src1961) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1962 : Request := ⟨⟨⟨2100,2930,632,72035⟩,278060332482560,2019119590628⟩,6,2,1,256983,10⟩

theorem cover1962 : Cover (Triangular src1962) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1963 : Request := ⟨⟨⟨2600,3628,783,76968⟩,527755772952576,4745819470168⟩,6,2,1,256983,10⟩

theorem cover1963 : Cover (Triangular src1963) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1964 : Request := ⟨⟨⟨3200,4465,963,95415⟩,983050615259136,10877088344236⟩,10,2,1,256983,10⟩

theorem cover1964 : Cover (Triangular src1964) 2579 2433 [2434, 2439, 2452, 2487, 2578, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1965 : Request := ⟨⟨⟨2600,3628,783,102741⟩,527755772952576,4745819470168⟩,13,2,1,256983,10⟩

theorem cover1965 : Cover (Triangular src1965) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1966 : Request := ⟨⟨⟨3950,5512,1189,113214⟩,1848744952463360,25255771038451⟩,13,2,1,256983,10⟩

theorem cover1966 : Cover (Triangular src1966) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical3. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src1967 : Request := ⟨⟨⟨3950,5512,1189,121491⟩,1848744952463360,25255771038451⟩,16,2,1,256983,10⟩

theorem cover1967 : Cover (Triangular src1967) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1968 : Request := ⟨⟨⟨4800,6698,1445,142930⟩,3317023033262080,55058665830093⟩,20,2,1,256983,10⟩

theorem cover1968 : Cover (Triangular src1968) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1969 : Request := ⟨⟨⟨1450,2023,436,42887⟩,91566841790464,459151377566⟩,0,2,1,256983,11⟩

theorem cover1969 : Cover (Triangular src1969) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1970 : Request := ⟨⟨⟨1750,2442,518,49883⟩,158964379549696,962176592398⟩,1,2,1,256983,11⟩

theorem cover1970 : Cover (Triangular src1970) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1971 : Request := ⟨⟨⟨1750,2442,518,55848⟩,158964379549696,962176592398⟩,3,2,1,256983,11⟩

theorem cover1971 : Cover (Triangular src1971) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1972 : Request := ⟨⟨⟨2100,2930,622,59126⟩,274699477319680,1994139134137⟩,3,2,1,256983,11⟩

theorem cover1972 : Cover (Triangular src1972) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1973 : Request := ⟨⟨⟨1750,2442,527,58125⟩,161065121873920,975196209190⟩,4,2,1,256983,11⟩

theorem cover1973 : Cover (Triangular src1973) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1974 : Request := ⟨⟨⟨2600,3628,783,83146⟩,527755772952576,4745819470168⟩,10,2,1,256983,11⟩

theorem cover1974 : Cover (Triangular src1974) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1975 : Request := ⟨⟨⟨3200,4465,963,88437⟩,983050615259136,10877088344236⟩,10,2,1,256983,11⟩

theorem cover1975 : Cover (Triangular src1975) 2579 2433 [2434, 2439, 2452, 2487, 2578, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1976 : Request := ⟨⟨⟨3200,4465,963,107134⟩,983050615259136,10877088344236⟩,16,2,1,256983,11⟩

theorem cover1976 : Cover (Triangular src1976) 2579 2433 [2434, 2439, 2452, 2486, 2576, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1977 : Request := ⟨⟨⟨3950,5512,1169,115485⟩,1824966114017280,24923274283249⟩,16,2,1,256983,11⟩

theorem cover1977 : Cover (Triangular src1977) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1978 : Request := ⟨⟨⟨4800,6698,1421,135816⟩,3274891856707584,54342858960622⟩,20,2,1,256983,11⟩

theorem cover1978 : Cover (Triangular src1978) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1979 : Request := ⟨⟨⟨5700,7954,1716,155667⟩,5553838907981824,109473260530676⟩,25,2,1,256983,11⟩

theorem cover1979 : Cover (Triangular src1979) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1980 : Request := ⟨⟨⟨1750,2442,527,42716⟩,161065121873920,975196209190⟩,0,2,1,256983,12⟩

theorem cover1980 : Cover (Triangular src1980) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1981 : Request := ⟨⟨⟨1750,2442,527,44972⟩,161065121873920,975196209190⟩,1,2,1,256983,12⟩

theorem cover1981 : Cover (Triangular src1981) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1982 : Request := ⟨⟨⟨1750,2442,527,47490⟩,161065121873920,975196209190⟩,2,2,1,256983,12⟩

theorem cover1982 : Cover (Triangular src1982) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1983 : Request := ⟨⟨⟨1750,2442,527,50317⟩,161065121873920,975196209190⟩,3,2,1,256983,12⟩

theorem cover1983 : Cover (Triangular src1983) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1984 : Request := ⟨⟨⟨1750,2442,527,53516⟩,161065121873920,975196209190⟩,4,2,1,256983,12⟩

theorem cover1984 : Cover (Triangular src1984) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1985 : Request := ⟨⟨⟨2100,2930,632,61439⟩,278060332482560,2019119590628⟩,6,2,1,256983,12⟩

theorem cover1985 : Cover (Triangular src1985) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1986 : Request := ⟨⟨⟨2600,3628,783,70770⟩,527755772952576,4745819470168⟩,8,2,1,256983,12⟩

theorem cover1986 : Cover (Triangular src1986) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1987 : Request := ⟨⟨⟨3200,4465,947,84025⟩,970564165959680,10735676910569⟩,10,2,1,256983,12⟩

theorem cover1987 : Cover (Triangular src1987) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1988 : Request := ⟨⟨⟨3200,4465,963,89293⟩,983050615259136,10877088344236⟩,13,2,1,256983,12⟩

theorem cover1988 : Cover (Triangular src1988) 2579 2433 [2434, 2439, 2452, 2487, 2578, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1989 : Request := ⟨⟨⟨3950,5512,1189,114895⟩,1848744952463360,25255771038451⟩,20,2,1,256983,12⟩

theorem cover1989 : Cover (Triangular src1989) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1990 : Request := ⟨⟨⟨5700,7954,1716,143638⟩,5553838907981824,109473260530676⟩,25,2,1,256983,12⟩

theorem cover1990 : Cover (Triangular src1990) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1991 : Request := ⟨⟨⟨1750,2442,527,39229⟩,161065121873920,975196209190⟩,0,2,1,256983,13⟩

theorem cover1991 : Cover (Triangular src1991) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1992 : Request := ⟨⟨⟨1750,2442,527,41270⟩,161065121873920,975196209190⟩,1,2,1,256983,13⟩

theorem cover1992 : Cover (Triangular src1992) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1993 : Request := ⟨⟨⟨1750,2442,527,43549⟩,161065121873920,975196209190⟩,2,2,1,256983,13⟩

theorem cover1993 : Cover (Triangular src1993) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1994 : Request := ⟨⟨⟨2100,2930,632,51200⟩,278060332482560,2019119590628⟩,4,2,1,256983,13⟩

theorem cover1994 : Cover (Triangular src1994) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1995 : Request := ⟨⟨⟨2100,2930,632,56297⟩,278060332482560,2019119590628⟩,6,2,1,256983,13⟩

theorem cover1995 : Cover (Triangular src1995) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1996 : Request := ⟨⟨⟨3200,4465,963,74910⟩,983050615259136,10877088344236⟩,10,2,1,256983,13⟩

theorem cover1996 : Cover (Triangular src1996) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1997 : Request := ⟨⟨⟨2600,3628,783,79976⟩,527755772952576,4745819470168⟩,13,2,1,256983,13⟩

theorem cover1997 : Cover (Triangular src1997) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1998 : Request := ⟨⟨⟨3950,5512,1189,95294⟩,1848744952463360,25255771038451⟩,16,2,1,256983,13⟩

theorem cover1998 : Cover (Triangular src1998) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1999 : Request := ⟨⟨⟨4800,6698,1445,112220⟩,3317023033262080,55058665830093⟩,20,2,1,256983,13⟩

theorem cover1999 : Cover (Triangular src1999) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2000 : Request := ⟨⟨⟨3950,5512,1169,125722⟩,1824966114017280,24923274283249⟩,25,2,1,256983,13⟩

theorem cover2000 : Cover (Triangular src2000) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2001 : Request := ⟨⟨⟨1450,2023,436,33087⟩,91566841790464,459151377566⟩,0,2,1,256983,14⟩

theorem cover2001 : Cover (Triangular src2001) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical4. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2002 : Request := ⟨⟨⟨2100,2931,632,41397⟩,278060332482560,2021337557218⟩,1,2,1,256983,14⟩

theorem cover2002 : Cover (Triangular src2002) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2003 : Request := ⟨⟨⟨2100,2930,632,42950⟩,278060332482560,2019119590628⟩,2,2,1,256983,14⟩

theorem cover2003 : Cover (Triangular src2003) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2004 : Request := ⟨⟨⟨1750,2442,518,43607⟩,158964379549696,962176592398⟩,3,2,1,256983,14⟩

theorem cover2004 : Cover (Triangular src2004) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2005 : Request := ⟨⟨⟨2100,2930,622,46347⟩,274699477319680,1994139134137⟩,3,2,1,256983,14⟩

theorem cover2005 : Cover (Triangular src2005) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2006 : Request := ⟨⟨⟨2600,3628,770,57223⟩,521059839508480,4684185417862⟩,6,2,1,256983,14⟩

theorem cover2006 : Cover (Triangular src2006) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2007 : Request := ⟨⟨⟨2600,3628,783,63914⟩,527755772952576,4745819470168⟩,10,2,1,256983,14⟩

theorem cover2007 : Cover (Triangular src2007) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2008 : Request := ⟨⟨⟨3200,4465,963,68431⟩,983050615259136,10877088344236⟩,10,2,1,256983,14⟩

theorem cover2008 : Cover (Triangular src2008) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2009 : Request := ⟨⟨⟨3950,5512,1189,81362⟩,1848744952463360,25255771038451⟩,13,2,1,256983,14⟩

theorem cover2009 : Cover (Triangular src2009) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2010 : Request := ⟨⟨⟨5700,7954,1716,120521⟩,5553838907981824,109473260530676⟩,25,2,1,256983,14⟩

theorem cover2010 : Cover (Triangular src2010) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2011 : Request := ⟨⟨⟨5700,7954,1716,135167⟩,5553838907981824,109473260530676⟩,32,2,1,256983,14⟩

theorem cover2011 : Cover (Triangular src2011) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2012 : Request := ⟨⟨⟨1450,2023,436,30024⟩,91566841790464,459151377566⟩,0,2,1,256983,15⟩

theorem cover2012 : Cover (Triangular src2012) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2013 : Request := ⟨⟨⟨1750,2442,518,35725⟩,158964379549696,962176592398⟩,1,2,1,256983,15⟩

theorem cover2013 : Cover (Triangular src2013) 2579 2433 [2435, 2444, 2468, 2533, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2014 : Request := ⟨⟨⟨1750,2442,527,38063⟩,161065121873920,975196209190⟩,3,2,1,256983,15⟩

theorem cover2014 : Cover (Triangular src2014) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2015 : Request := ⟨⟨⟨2100,2930,632,40676⟩,278060332482560,2019119590628⟩,3,2,1,256983,15⟩

theorem cover2015 : Cover (Triangular src2015) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2016 : Request := ⟨⟨⟨1750,2442,527,40354⟩,161065121873920,975196209190⟩,4,2,1,256983,15⟩

theorem cover2016 : Cover (Triangular src2016) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2017 : Request := ⟨⟨⟨2100,2930,622,44172⟩,274699477319680,1994139134137⟩,4,2,1,256983,15⟩

theorem cover2017 : Cover (Triangular src2017) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2018 : Request := ⟨⟨⟨2600,3628,783,53712⟩,527755772952576,4745819470168⟩,8,2,1,256983,15⟩

theorem cover2018 : Cover (Triangular src2018) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2019 : Request := ⟨⟨⟨3200,4465,947,65024⟩,970564165959680,10735676910569⟩,10,2,1,256983,15⟩

theorem cover2019 : Cover (Triangular src2019) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2020 : Request := ⟨⟨⟨3200,4465,963,67734⟩,983050615259136,10877088344236⟩,13,2,1,256983,15⟩

theorem cover2020 : Cover (Triangular src2020) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2021 : Request := ⟨⟨⟨4800,6698,1445,93190⟩,3317023033262080,55058665830093⟩,20,2,1,256983,15⟩

theorem cover2021 : Cover (Triangular src2021) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2022 : Request := ⟨⟨⟨5700,7954,1716,122556⟩,5553838907981824,109473260530676⟩,32,2,1,256983,15⟩

theorem cover2022 : Cover (Triangular src2022) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2023 : Request := ⟨⟨⟨1450,2023,436,27107⟩,91566841790464,459151377566⟩,0,2,1,256983,16⟩

theorem cover2023 : Cover (Triangular src2023) 2579 2433 [2435, 2444, 2468, 2532, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2024 : Request := ⟨⟨⟨1750,2442,527,30952⟩,161065121873920,975196209190⟩,1,2,1,256983,16⟩

theorem cover2024 : Cover (Triangular src2024) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2025 : Request := ⟨⟨⟨2100,2930,632,35406⟩,278060332482560,2019119590628⟩,2,2,1,256983,16⟩

theorem cover2025 : Cover (Triangular src2025) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2026 : Request := ⟨⟨⟨2100,2930,632,36802⟩,278060332482560,2019119590628⟩,3,2,1,256983,16⟩

theorem cover2026 : Cover (Triangular src2026) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2027 : Request := ⟨⟨⟨1750,2442,527,36291⟩,161065121873920,975196209190⟩,4,2,1,256983,16⟩

theorem cover2027 : Cover (Triangular src2027) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2028 : Request := ⟨⟨⟨2100,2930,632,38329⟩,278060332482560,2019119590628⟩,4,2,1,256983,16⟩

theorem cover2028 : Cover (Triangular src2028) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2029 : Request := ⟨⟨⟨2600,3628,783,48484⟩,527755772952576,4745819470168⟩,8,2,1,256983,16⟩

theorem cover2029 : Cover (Triangular src2029) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2030 : Request := ⟨⟨⟨3200,4465,947,59160⟩,970564165959680,10735676910569⟩,10,2,1,256983,16⟩

theorem cover2030 : Cover (Triangular src2030) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2031 : Request := ⟨⟨⟨3200,4465,963,61113⟩,983050615259136,10877088344236⟩,13,2,1,256983,16⟩

theorem cover2031 : Cover (Triangular src2031) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2032 : Request := ⟨⟨⟨4800,6698,1445,84326⟩,3317023033262080,55058665830093⟩,20,2,1,256983,16⟩

theorem cover2032 : Cover (Triangular src2032) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2033 : Request := ⟨⟨⟨5700,7954,1716,110524⟩,5553838907981824,109473260530676⟩,32,2,1,256983,16⟩

theorem cover2033 : Cover (Triangular src2033) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2034 : Request := ⟨⟨⟨1750,2442,527,26666⟩,161065121873920,975196209190⟩,0,2,1,256983,17⟩

theorem cover2034 : Cover (Triangular src2034) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2035 : Request := ⟨⟨⟨1750,2442,527,27882⟩,161065121873920,975196209190⟩,1,2,1,256983,17⟩

theorem cover2035 : Cover (Triangular src2035) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2036 : Request := ⟨⟨⟨1750,2442,527,29236⟩,161065121873920,975196209190⟩,2,2,1,256983,17⟩

theorem cover2036 : Cover (Triangular src2036) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical5. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2037 : Request := ⟨⟨⟨1750,2442,527,30751⟩,161065121873920,975196209190⟩,3,2,1,256983,17⟩

theorem cover2037 : Cover (Triangular src2037) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2038 : Request := ⟨⟨⟨1750,2442,527,32462⟩,161065121873920,975196209190⟩,4,2,1,256983,17⟩

theorem cover2038 : Cover (Triangular src2038) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2039 : Request := ⟨⟨⟨2100,2930,632,37512⟩,278060332482560,2019119590628⟩,6,2,1,256983,17⟩

theorem cover2039 : Cover (Triangular src2039) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2040 : Request := ⟨⟨⟨2600,3628,783,43576⟩,527755772952576,4745819470168⟩,8,2,1,256983,17⟩

theorem cover2040 : Cover (Triangular src2040) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2041 : Request := ⟨⟨⟨3200,4465,963,50738⟩,983050615259136,10877088344236⟩,10,2,1,256983,17⟩

theorem cover2041 : Cover (Triangular src2041) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2042 : Request := ⟨⟨⟨3200,4465,963,54890⟩,983050615259136,10877088344236⟩,13,2,1,256983,17⟩

theorem cover2042 : Cover (Triangular src2042) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2043 : Request := ⟨⟨⟨4800,6698,1445,76023⟩,3317023033262080,55058665830093⟩,20,2,1,256983,17⟩

theorem cover2043 : Cover (Triangular src2043) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2044 : Request := ⟨⟨⟨5700,7954,1716,99208⟩,5553838907981824,109473260530676⟩,32,2,1,256983,17⟩

theorem cover2044 : Cover (Triangular src2044) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2045 : Request := ⟨⟨⟨1450,2023,436,21842⟩,91566841790464,459151377566⟩,0,2,1,256983,18⟩

theorem cover2045 : Cover (Triangular src2045) 2579 2433 [2435, 2444, 2468, 2533, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2046 : Request := ⟨⟨⟨1750,2442,527,25059⟩,161065121873920,975196209190⟩,1,2,1,256983,18⟩

theorem cover2046 : Cover (Triangular src2046) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2047 : Request := ⟨⟨⟨1750,2442,527,26202⟩,161065121873920,975196209190⟩,2,2,1,256983,18⟩

theorem cover2047 : Cover (Triangular src2047) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2048 : Request := ⟨⟨⟨2100,2930,632,29839⟩,278060332482560,2019119590628⟩,3,2,1,256983,18⟩

theorem cover2048 : Cover (Triangular src2048) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2049 : Request := ⟨⟨⟨1750,2442,527,28917⟩,161065121873920,975196209190⟩,4,2,1,256983,18⟩

theorem cover2049 : Cover (Triangular src2049) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2050 : Request := ⟨⟨⟨2100,2930,632,30948⟩,278060332482560,2019119590628⟩,4,2,1,256983,18⟩

theorem cover2050 : Cover (Triangular src2050) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2051 : Request := ⟨⟨⟨2600,3628,783,39053⟩,527755772952576,4745819470168⟩,8,2,1,256983,18⟩

theorem cover2051 : Cover (Triangular src2051) 2579 2433 [2434, 2440, 2456, 2498, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2052 : Request := ⟨⟨⟨3200,4465,963,45637⟩,983050615259136,10877088344236⟩,10,2,1,256983,18⟩

theorem cover2052 : Cover (Triangular src2052) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2053 : Request := ⟨⟨⟨3200,4465,963,49146⟩,983050615259136,10877088344236⟩,13,2,1,256983,18⟩

theorem cover2053 : Cover (Triangular src2053) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2054 : Request := ⟨⟨⟨4800,6698,1445,84978⟩,3317023033262080,55058665830093⟩,32,2,1,256983,18⟩

theorem cover2054 : Cover (Triangular src2054) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2055 : Request := ⟨⟨⟨5700,7954,1716,88754⟩,5553838907981824,109473260530676⟩,32,2,1,256983,18⟩

theorem cover2055 : Cover (Triangular src2055) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2056 : Request := ⟨⟨⟨1450,2023,436,19562⟩,91566841790464,459151377566⟩,0,2,1,256983,19⟩

theorem cover2056 : Cover (Triangular src2056) 2579 2433 [2435, 2444, 2468, 2533, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2057 : Request := ⟨⟨⟨1750,2442,527,22518⟩,161065121873920,975196209190⟩,1,2,1,256983,19⟩

theorem cover2057 : Cover (Triangular src2057) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2058 : Request := ⟨⟨⟨2100,2930,632,26836⟩,278060332482560,2019119590628⟩,3,2,1,256983,19⟩

theorem cover2058 : Cover (Triangular src2058) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2059 : Request := ⟨⟨⟨2100,2930,632,27758⟩,278060332482560,2019119590628⟩,4,2,1,256983,19⟩

theorem cover2059 : Cover (Triangular src2059) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2060 : Request := ⟨⟨⟨2600,3628,783,34973⟩,527755772952576,4745819470168⟩,8,2,1,256983,19⟩

theorem cover2060 : Cover (Triangular src2060) 2579 2433 [2434, 2440, 2456, 2498, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2061 : Request := ⟨⟨⟨3200,4465,963,43957⟩,983050615259136,10877088344236⟩,13,2,1,256983,19⟩

theorem cover2061 : Cover (Triangular src2061) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2062 : Request := ⟨⟨⟨5700,7954,1716,79307⟩,5553838907981824,109473260530676⟩,32,2,1,256983,19⟩

theorem cover2062 : Cover (Triangular src2062) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2063 : Request := ⟨⟨⟨6900,9628,2077,136716⟩,9849424459857920,234966243278304⟩,65,2,1,256983,19⟩

theorem cover2063 : Cover (Triangular src2063) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2064 : Request := ⟨⟨⟨8300,11582,2498,133661⟩,17139238515245056,491880571317053⟩,65,2,1,256983,19⟩

theorem cover2064 : Cover (Triangular src2064) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2065 : Request := ⟨⟨⟨10000,13955,3010,140635⟩,29974681586237440,1036603432174989⟩,65,2,1,256983,19⟩

theorem cover2065 : Cover (Triangular src2065) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2066 : Request := ⟨⟨⟨1450,2023,436,17554⟩,91566841790464,459151377566⟩,0,2,1,256983,20⟩

theorem cover2066 : Cover (Triangular src2066) 2579 2433 [2435, 2444, 2468, 2533, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2067 : Request := ⟨⟨⟨1450,2023,436,18436⟩,91566841790464,459151377566⟩,1,2,1,256983,20⟩

theorem cover2067 : Cover (Triangular src2067) 2579 2433 [2435, 2444, 2468, 2533, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2068 : Request := ⟨⟨⟨1750,2442,537,20387⟩,163381988556800,989573241440⟩,2,2,1,256983,20⟩

theorem cover2068 : Cover (Triangular src2068) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2069 : Request := ⟨⟨⟨1750,2442,527,21920⟩,161065121873920,975196209190⟩,3,2,1,256983,20⟩

theorem cover2069 : Cover (Triangular src2069) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2070 : Request := ⟨⟨⟨2100,2930,632,26671⟩,278060332482560,2019119590628⟩,6,2,1,256983,20⟩

theorem cover2070 : Cover (Triangular src2070) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2071 : Request := ⟨⟨⟨2600,3628,783,33149⟩,527755772952576,4745819470168⟩,10,2,1,256983,20⟩

theorem cover2071 : Cover (Triangular src2071) 2579 2433 [2434, 2440, 2456, 2498, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical6. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2072 : Request := ⟨⟨⟨3950,5512,1189,50049⟩,1848744952463360,25255771038451⟩,20,2,1,256983,20⟩

theorem cover2072 : Cover (Triangular src2072) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2073 : Request := ⟨⟨⟨4800,6698,1445,78274⟩,3317023033262080,55058665830093⟩,40,2,1,256983,20⟩

theorem cover2073 : Cover (Triangular src2073) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2074 : Request := ⟨⟨⟨6900,9629,2077,85238⟩,9849424459857920,235044796335102⟩,40,2,1,256983,20⟩

theorem cover2074 : Cover (Triangular src2074) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2075 : Request := ⟨⟨⟨6900,9628,2077,118434⟩,9849424459857920,234966243278304⟩,65,2,1,256983,20⟩

theorem cover2075 : Cover (Triangular src2075) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2076 : Request := ⟨⟨⟨10000,13955,3010,125771⟩,29974681586237440,1036603432174989⟩,65,2,1,256983,20⟩

theorem cover2076 : Cover (Triangular src2076) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2077 : Request := ⟨⟨⟨1750,2442,537,17151⟩,163381988556800,989573241440⟩,0,2,1,256983,21⟩

theorem cover2077 : Cover (Triangular src2077) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2078 : Request := ⟨⟨⟨1750,2442,527,18367⟩,161065121873920,975196209190⟩,1,2,1,256983,21⟩

theorem cover2078 : Cover (Triangular src2078) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2079 : Request := ⟨⟨⟨1750,2442,527,18995⟩,161065121873920,975196209190⟩,2,2,1,256983,21⟩

theorem cover2079 : Cover (Triangular src2079) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2080 : Request := ⟨⟨⟨1750,2442,527,20453⟩,161065121873920,975196209190⟩,4,2,1,256983,21⟩

theorem cover2080 : Cover (Triangular src2080) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2081 : Request := ⟨⟨⟨2100,2930,632,22540⟩,278060332482560,2019119590628⟩,4,2,1,256983,21⟩

theorem cover2081 : Cover (Triangular src2081) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2082 : Request := ⟨⟨⟨2600,3628,798,27226⟩,535425056505856,4816500515660⟩,8,2,1,256983,21⟩

theorem cover2082 : Cover (Triangular src2082) 2579 2433 [2434, 2440, 2455, 2494, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2083 : Request := ⟨⟨⟨3200,4465,963,37728⟩,983050615259136,10877088344236⟩,16,2,1,256983,21⟩

theorem cover2083 : Cover (Triangular src2083) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2084 : Request := ⟨⟨⟨5700,7954,1750,61233⟩,5637370734182400,111160708353364⟩,32,2,1,256983,21⟩

theorem cover2084 : Cover (Triangular src2084) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2085 : Request := ⟨⟨⟨4800,6698,1445,68286⟩,3317023033262080,55058665830093⟩,40,2,1,256983,21⟩

theorem cover2085 : Cover (Triangular src2085) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2086 : Request := ⟨⟨⟨6900,9628,2077,102712⟩,9849424459857920,234966243278304⟩,65,2,1,256983,21⟩

theorem cover2086 : Cover (Triangular src2086) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2087 : Request := ⟨⟨⟨10000,13955,3070,108301⟩,30428373265940480,1052683166434338⟩,65,2,1,256983,21⟩

theorem cover2087 : Cover (Triangular src2087) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2088 : Request := ⟨⟨⟨1200,1674,361,12912⟩,51955677528064,215563369662⟩,0,2,1,256983,22⟩

theorem cover2088 : Cover (Triangular src2088) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2089 : Request := ⟨⟨⟨1450,2023,445,14275⟩,92998964346880,466511127281⟩,1,2,1,256983,22⟩

theorem cover2089 : Cover (Triangular src2089) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2090 : Request := ⟨⟨⟨1450,2023,445,14867⟩,92998964346880,466511127281⟩,2,2,1,256983,22⟩

theorem cover2090 : Cover (Triangular src2090) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2091 : Request := ⟨⟨⟨1750,2442,537,17665⟩,163381988556800,989573241440⟩,4,2,1,256983,22⟩

theorem cover2091 : Cover (Triangular src2091) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2092 : Request := ⟨⟨⟨2100,2930,632,21621⟩,278060332482560,2019119590628⟩,6,2,1,256983,22⟩

theorem cover2092 : Cover (Triangular src2092) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2093 : Request := ⟨⟨⟨2600,3628,783,26844⟩,527755772952576,4745819470168⟩,10,2,1,256983,22⟩

theorem cover2093 : Cover (Triangular src2093) 2579 2433 [2435, 2442, 2461, 2511, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2094 : Request := ⟨⟨⟨3950,5512,1213,38818⟩,1877062482395136,25652240151764⟩,20,2,1,256983,22⟩

theorem cover2094 : Cover (Triangular src2094) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2095 : Request := ⟨⟨⟨6900,9628,2077,75848⟩,9849424459857920,234966243278304⟩,50,2,1,256983,22⟩

theorem cover2095 : Cover (Triangular src2095) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2096 : Request := ⟨⟨⟨6900,9628,2077,89672⟩,9849424459857920,234966243278304⟩,65,2,1,256983,22⟩

theorem cover2096 : Cover (Triangular src2096) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2097 : Request := ⟨⟨⟨8300,11582,2548,89022⟩,17399709518790656,499541547131788⟩,65,2,1,256983,22⟩

theorem cover2097 : Cover (Triangular src2097) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2098 : Request := ⟨⟨⟨10000,13955,3010,102261⟩,29974681586237440,1036603432174989⟩,65,2,1,256983,22⟩

theorem cover2098 : Cover (Triangular src2098) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2099 : Request := ⟨⟨⟨1200,1674,368,11191⟩,52718727069696,218807905514⟩,0,2,1,256983,23⟩

theorem cover2099 : Cover (Triangular src2099) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2100 : Request := ⟨⟨⟨1450,2023,445,13012⟩,92998964346880,466511127281⟩,1,2,1,256983,23⟩

theorem cover2100 : Cover (Triangular src2100) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2101 : Request := ⟨⟨⟨1750,2442,527,16276⟩,161065121873920,975196209190⟩,3,2,1,256983,23⟩

theorem cover2101 : Cover (Triangular src2101) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2102 : Request := ⟨⟨⟨1750,2442,527,16759⟩,161065121873920,975196209190⟩,4,2,1,256983,23⟩

theorem cover2102 : Cover (Triangular src2102) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2103 : Request := ⟨⟨⟨2100,2930,632,19729⟩,278060332482560,2019119590628⟩,6,2,1,256983,23⟩

theorem cover2103 : Cover (Triangular src2103) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2104 : Request := ⟨⟨⟨2100,2930,645,19778⟩,282396798484480,2051392203643⟩,8,2,1,256983,23⟩

theorem cover2104 : Cover (Triangular src2104) 2579 2433 [2435, 2442, 2461, 2511, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2105 : Request := ⟨⟨⟨2600,3628,798,24892⟩,535425056505856,4816500515660⟩,13,2,1,256983,23⟩

theorem cover2105 : Cover (Triangular src2105) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2106 : Request := ⟨⟨⟨4800,6698,1474,45628⟩,3367547627110400,55918169002031⟩,32,2,1,256983,23⟩

theorem cover2106 : Cover (Triangular src2106) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical7. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2107 : Request := ⟨⟨⟨6900,9628,2077,79188⟩,9849424459857920,234966243278304⟩,65,2,1,256983,23⟩

theorem cover2107 : Cover (Triangular src2107) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2108 : Request := ⟨⟨⟨10000,13955,3070,89198⟩,30428373265940480,1052683166434338⟩,65,2,1,256983,23⟩

theorem cover2108 : Cover (Triangular src2108) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2109 : Request := ⟨⟨⟨8300,11581,2498,99780⟩,17139238515245056,491743896877039⟩,85,2,1,256983,23⟩

theorem cover2109 : Cover (Triangular src2109) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2110 : Request := ⟨⟨⟨1200,1674,368,10273⟩,52718727069696,218807905514⟩,0,2,1,256983,24⟩

theorem cover2110 : Cover (Triangular src2110) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2111 : Request := ⟨⟨⟨1450,2023,445,12011⟩,92998964346880,466511127281⟩,1,2,1,256983,24⟩

theorem cover2111 : Cover (Triangular src2111) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2112 : Request := ⟨⟨⟨1450,2023,445,12372⟩,92998964346880,466511127281⟩,2,2,1,256983,24⟩

theorem cover2112 : Cover (Triangular src2112) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2113 : Request := ⟨⟨⟨1750,2442,537,14771⟩,163381988556800,989573241440⟩,4,2,1,256983,24⟩

theorem cover2113 : Cover (Triangular src2113) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2114 : Request := ⟨⟨⟨2100,2930,645,18126⟩,282396798484480,2051392203643⟩,8,2,1,256983,24⟩

theorem cover2114 : Cover (Triangular src2114) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2115 : Request := ⟨⟨⟨2600,3628,798,22764⟩,535425056505856,4816500515660⟩,13,2,1,256983,24⟩

theorem cover2115 : Cover (Triangular src2115) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2116 : Request := ⟨⟨⟨4800,6698,1474,41770⟩,3367547627110400,55918169002031⟩,32,2,1,256983,24⟩

theorem cover2116 : Cover (Triangular src2116) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2117 : Request := ⟨⟨⟨6900,9628,2077,70939⟩,9849424459857920,234966243278304⟩,65,2,1,256983,24⟩

theorem cover2117 : Cover (Triangular src2117) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2118 : Request := ⟨⟨⟨8300,11582,2548,73210⟩,17399709518790656,499541547131788⟩,65,2,1,256983,24⟩

theorem cover2118 : Cover (Triangular src2118) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2119 : Request := ⟨⟨⟨8300,11581,2498,88701⟩,17139238515245056,491743896877039⟩,85,2,1,256983,24⟩

theorem cover2119 : Cover (Triangular src2119) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2120 : Request := ⟨⟨⟨1000,1395,307,8526⟩,30557599170560,105715278267⟩,0,2,1,256983,25⟩

theorem cover2120 : Cover (Triangular src2120) 2579 2433 [2436, 2447, 2477, 2560, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2121 : Request := ⟨⟨⟨1200,1674,368,9876⟩,52718727069696,218807905514⟩,1,2,1,256983,25⟩

theorem cover2121 : Cover (Triangular src2121) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2122 : Request := ⟨⟨⟨1450,2023,445,11510⟩,92998964346880,466511127281⟩,2,2,1,256983,25⟩

theorem cover2122 : Cover (Triangular src2122) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2123 : Request := ⟨⟨⟨1450,2023,445,11827⟩,92998964346880,466511127281⟩,3,2,1,256983,25⟩

theorem cover2123 : Cover (Triangular src2123) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2124 : Request := ⟨⟨⟨1450,2023,445,12176⟩,92998964346880,466511127281⟩,4,2,1,256983,25⟩

theorem cover2124 : Cover (Triangular src2124) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2125 : Request := ⟨⟨⟨1750,2442,537,14397⟩,163381988556800,989573241440⟩,6,2,1,256983,25⟩

theorem cover2125 : Cover (Triangular src2125) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2126 : Request := ⟨⟨⟨2100,2930,645,17502⟩,282396798484480,2051392203643⟩,10,2,1,256983,25⟩

theorem cover2126 : Cover (Triangular src2126) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2127 : Request := ⟨⟨⟨3200,4465,982,26529⟩,997767489781760,11043969901736⟩,20,2,1,256983,25⟩

theorem cover2127 : Cover (Triangular src2127) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2128 : Request := ⟨⟨⟨4800,6698,1474,41651⟩,3367547627110400,55918169002031⟩,40,2,1,256983,25⟩

theorem cover2128 : Cover (Triangular src2128) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2129 : Request := ⟨⟨⟨8300,11581,2498,80160⟩,17139238515245056,491743896877039⟩,85,2,1,256983,25⟩

theorem cover2129 : Cover (Triangular src2129) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2130 : Request := ⟨⟨⟨10000,13954,3070,83252⟩,30428373265940480,1052440252760428⟩,85,2,1,256983,25⟩

theorem cover2130 : Cover (Triangular src2130) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2131 : Request := ⟨⟨⟨1000,1395,307,7940⟩,30557599170560,105715278267⟩,0,2,1,256983,26⟩

theorem cover2131 : Cover (Triangular src2131) 2579 2433 [2436, 2447, 2477, 2560, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2132 : Request := ⟨⟨⟨1000,1395,307,8269⟩,30557599170560,105715278267⟩,1,2,1,256983,26⟩

theorem cover2132 : Cover (Triangular src2132) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2133 : Request := ⟨⟨⟨1200,1674,368,9248⟩,52718727069696,218807905514⟩,1,2,1,256983,26⟩

theorem cover2133 : Cover (Triangular src2133) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2134 : Request := ⟨⟨⟨1200,1674,368,9538⟩,52718727069696,218807905514⟩,2,2,1,256983,26⟩

theorem cover2134 : Cover (Triangular src2134) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2135 : Request := ⟨⟨⟨1450,2023,445,11369⟩,92998964346880,466511127281⟩,4,2,1,256983,26⟩

theorem cover2135 : Cover (Triangular src2135) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2136 : Request := ⟨⟨⟨1750,2442,537,14075⟩,163381988556800,989573241440⟩,8,2,1,256983,26⟩

theorem cover2136 : Cover (Triangular src2136) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2137 : Request := ⟨⟨⟨2100,2930,645,17304⟩,282396798484480,2051392203643⟩,13,2,1,256983,26⟩

theorem cover2137 : Cover (Triangular src2137) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2138 : Request := ⟨⟨⟨4800,6698,1474,38700⟩,3367547627110400,55918169002031⟩,40,2,1,256983,26⟩

theorem cover2138 : Cover (Triangular src2138) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2139 : Request := ⟨⟨⟨8300,11581,2548,69838⟩,17399709518790656,499402661779949⟩,85,2,1,256983,26⟩

theorem cover2139 : Cover (Triangular src2139) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2140 : Request := ⟨⟨⟨10000,13954,3070,77844⟩,30428373265940480,1052440252760428⟩,85,2,1,256983,26⟩

theorem cover2140 : Cover (Triangular src2140) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2141 : Request := ⟨⟨⟨10000,13953,3070,86299⟩,30428373265940480,1052197377228338⟩,110,2,1,256983,26⟩

theorem cover2141 : Cover (Triangular src2141) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

end Merged_CP_Batch_MidJoinStockPhysical0_2505746063b0bc71

-- merge9 module CP_Batch_MidJoinStockPhysical8_9df7cf090c458c9f
section Merged_CP_Batch_MidJoinStockPhysical8_9df7cf090c458c9f

/- Transported from Checkpoint.MidJoinStockPhysical8. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2142 : Request := ⟨⟨⟨1000,1395,307,7487⟩,30557599170560,105715278267⟩,0,2,1,256983,27⟩

theorem cover2142 : Cover (Triangular src2142) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2143 : Request := ⟨⟨⟨1200,1674,368,8756⟩,52718727069696,218807905514⟩,1,2,1,256983,27⟩

theorem cover2143 : Cover (Triangular src2143) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2144 : Request := ⟨⟨⟨1200,1674,368,8993⟩,52718727069696,218807905514⟩,2,2,1,256983,27⟩

theorem cover2144 : Cover (Triangular src2144) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2145 : Request := ⟨⟨⟨1200,1674,368,9254⟩,52718727069696,218807905514⟩,3,2,1,256983,27⟩

theorem cover2145 : Cover (Triangular src2145) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2146 : Request := ⟨⟨⟨1200,1674,368,9545⟩,52718727069696,218807905514⟩,4,2,1,256983,27⟩

theorem cover2146 : Cover (Triangular src2146) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2147 : Request := ⟨⟨⟨1450,2023,445,11257⟩,92998964346880,466511127281⟩,6,2,1,256983,27⟩

theorem cover2147 : Cover (Triangular src2147) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2148 : Request := ⟨⟨⟨1750,2442,537,13803⟩,163381988556800,989573241440⟩,10,2,1,256983,27⟩

theorem cover2148 : Cover (Triangular src2148) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2149 : Request := ⟨⟨⟨2600,3628,798,20567⟩,535425056505856,4816500515660⟩,20,2,1,256983,27⟩

theorem cover2149 : Cover (Triangular src2149) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2150 : Request := ⟨⟨⟨3950,5512,1213,30202⟩,1877062482395136,25652240151764⟩,32,2,1,256983,27⟩

theorem cover2150 : Cover (Triangular src2150) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2151 : Request := ⟨⟨⟨6900,9628,2118,53188⟩,9997036108906496,238575106344005⟩,65,2,1,256983,27⟩

theorem cover2151 : Cover (Triangular src2151) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2152 : Request := ⟨⟨⟨10000,13953,3070,80369⟩,30428373265940480,1052197377228338⟩,110,2,1,256983,27⟩

theorem cover2152 : Cover (Triangular src2152) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2153 : Request := ⟨⟨⟨825,1151,253,6309⟩,17161575202816,49010625289⟩,0,2,1,256983,28⟩

theorem cover2153 : Cover (Triangular src2153) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2154 : Request := ⟨⟨⟨1000,1395,307,7347⟩,30557599170560,105715278267⟩,1,2,1,256983,28⟩

theorem cover2154 : Cover (Triangular src2154) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2155 : Request := ⟨⟨⟨1000,1395,307,7592⟩,30557599170560,105715278267⟩,2,2,1,256983,28⟩

theorem cover2155 : Cover (Triangular src2155) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2156 : Request := ⟨⟨⟨1200,1674,368,8780⟩,52718727069696,218807905514⟩,3,2,1,256983,28⟩

theorem cover2156 : Cover (Triangular src2156) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2157 : Request := ⟨⟨⟨1200,1674,368,9018⟩,52718727069696,218807905514⟩,4,2,1,256983,28⟩

theorem cover2157 : Cover (Triangular src2157) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2158 : Request := ⟨⟨⟨1450,2023,445,10670⟩,92998964346880,466511127281⟩,6,2,1,256983,28⟩

theorem cover2158 : Cover (Triangular src2158) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2159 : Request := ⟨⟨⟨1750,2442,537,13058⟩,163381988556800,989573241440⟩,10,2,1,256983,28⟩

theorem cover2159 : Cover (Triangular src2159) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2160 : Request := ⟨⟨⟨2100,2930,645,16138⟩,282396798484480,2051392203643⟩,16,2,1,256983,28⟩

theorem cover2160 : Cover (Triangular src2160) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2161 : Request := ⟨⟨⟨3950,5511,1213,30632⟩,1877062482395136,25637257621145⟩,40,2,1,256983,28⟩

theorem cover2161 : Cover (Triangular src2161) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2162 : Request := ⟨⟨⟨5700,7953,1750,45052⟩,5637370734182400,111115710437454⟩,65,2,1,256983,28⟩

theorem cover2162 : Cover (Triangular src2162) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2163 : Request := ⟨⟨⟨10000,13953,3070,75822⟩,30428373265940480,1052197377228338⟩,110,2,1,256983,28⟩

theorem cover2163 : Cover (Triangular src2163) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2164 : Request := ⟨⟨⟨825,1151,253,6005⟩,17161575202816,49010625289⟩,0,2,1,256983,29⟩

theorem cover2164 : Cover (Triangular src2164) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2165 : Request := ⟨⟨⟨1000,1395,307,7027⟩,30557599170560,105715278267⟩,1,2,1,256983,29⟩

theorem cover2165 : Cover (Triangular src2165) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2166 : Request := ⟨⟨⟨1000,1395,307,7232⟩,30557599170560,105715278267⟩,2,2,1,256983,29⟩

theorem cover2166 : Cover (Triangular src2166) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2167 : Request := ⟨⟨⟨1000,1395,307,7461⟩,30557599170560,105715278267⟩,3,2,1,256983,29⟩

theorem cover2167 : Cover (Triangular src2167) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2168 : Request := ⟨⟨⟨1200,1674,368,8603⟩,52718727069696,218807905514⟩,4,2,1,256983,29⟩

theorem cover2168 : Cover (Triangular src2168) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2169 : Request := ⟨⟨⟨1200,1674,368,9062⟩,52718727069696,218807905514⟩,6,2,1,256983,29⟩

theorem cover2169 : Cover (Triangular src2169) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2170 : Request := ⟨⟨⟨1450,2023,445,11116⟩,92998964346880,466511127281⟩,10,2,1,256983,29⟩

theorem cover2170 : Cover (Triangular src2170) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2171 : Request := ⟨⟨⟨2600,3628,798,19709⟩,535425056505856,4816500515660⟩,25,2,1,256983,29⟩

theorem cover2171 : Cover (Triangular src2171) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2172 : Request := ⟨⟨⟨5700,7953,1750,42697⟩,5637370734182400,111115710437454⟩,65,2,1,256983,29⟩

theorem cover2172 : Cover (Triangular src2172) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2173 : Request := ⟨⟨⟨8300,11580,2548,65010⟩,17399709518790656,499263802703202⟩,110,2,1,256983,29⟩

theorem cover2173 : Cover (Triangular src2173) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2174 : Request := ⟨⟨⟨10000,13953,3070,72253⟩,30428373265940480,1052197377228338⟩,110,2,1,256983,29⟩

theorem cover2174 : Cover (Triangular src2174) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2175 : Request := ⟨⟨⟨690,963,212,5172⟩,10065769922560,24078187611⟩,0,2,1,256983,30⟩

theorem cover2175 : Cover (Triangular src2175) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2176 : Request := ⟨⟨⟨825,1151,253,5962⟩,17161575202816,49010625289⟩,1,2,1,256983,30⟩

theorem cover2176 : Cover (Triangular src2176) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical9. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2177 : Request := ⟨⟨⟨1000,1395,301,7413⟩,30103476895744,104105680031⟩,3,2,1,256983,30⟩

theorem cover2177 : Cover (Triangular src2177) 2579 2433 [2437, 2451, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2178 : Request := ⟨⟨⟨1000,1395,307,7353⟩,30557599170560,105715278267⟩,4,2,1,256983,30⟩

theorem cover2178 : Cover (Triangular src2178) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2179 : Request := ⟨⟨⟨1200,1674,368,8658⟩,52718727069696,218807905514⟩,6,2,1,256983,30⟩

theorem cover2179 : Cover (Triangular src2179) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2180 : Request := ⟨⟨⟨1450,2023,445,10601⟩,92998964346880,466511127281⟩,10,2,1,256983,30⟩

theorem cover2180 : Cover (Triangular src2180) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2181 : Request := ⟨⟨⟨1750,2441,537,13209⟩,163381988556800,988269431527⟩,16,2,1,256983,30⟩

theorem cover2181 : Cover (Triangular src2181) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2182 : Request := ⟨⟨⟨3200,4465,982,22932⟩,997767489781760,11043969901736⟩,32,2,1,256983,30⟩

theorem cover2182 : Cover (Triangular src2182) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2183 : Request := ⟨⟨⟨6900,9627,2118,50328⟩,9997036108906496,238495318333820⟩,85,2,1,256983,30⟩

theorem cover2183 : Cover (Triangular src2183) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2184 : Request := ⟨⟨⟨8300,11580,2548,61825⟩,17399709518790656,499263802703202⟩,110,2,1,256983,30⟩

theorem cover2184 : Cover (Triangular src2184) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2185 : Request := ⟨⟨⟨10000,13952,3070,77132⟩,30428373265940480,1051954539834997⟩,145,2,1,256983,30⟩

theorem cover2185 : Cover (Triangular src2185) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2186 : Request := ⟨⟨⟨690,963,212,4956⟩,10065769922560,24078187611⟩,0,2,1,256983,31⟩

theorem cover2186 : Cover (Triangular src2186) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2187 : Request := ⟨⟨⟨825,1151,253,5736⟩,17161575202816,49010625289⟩,1,2,1,256983,31⟩

theorem cover2187 : Cover (Triangular src2187) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2188 : Request := ⟨⟨⟨825,1151,253,5931⟩,17161575202816,49010625289⟩,2,2,1,256983,31⟩

theorem cover2188 : Cover (Triangular src2188) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2189 : Request := ⟨⟨⟨1000,1395,307,7061⟩,30557599170560,105715278267⟩,4,2,1,256983,31⟩

theorem cover2189 : Cover (Triangular src2189) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2190 : Request := ⟨⟨⟨1200,1674,368,8331⟩,52718727069696,218807905514⟩,6,2,1,256983,31⟩

theorem cover2190 : Cover (Triangular src2190) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2191 : Request := ⟨⟨⟨1200,1674,368,8728⟩,52718727069696,218807905514⟩,8,2,1,256983,31⟩

theorem cover2191 : Cover (Triangular src2191) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2192 : Request := ⟨⟨⟨1450,2023,445,10186⟩,92998964346880,466511127281⟩,10,2,1,256983,31⟩

theorem cover2192 : Cover (Triangular src2192) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2193 : Request := ⟨⟨⟨1750,2441,551,12437⟩,166595992223744,1008217465165⟩,16,2,1,256983,31⟩

theorem cover2193 : Cover (Triangular src2193) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2194 : Request := ⟨⟨⟨3200,4464,1008,23244⟩,1017717693874176,11262426748352⟩,40,2,1,256983,31⟩

theorem cover2194 : Cover (Triangular src2194) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2195 : Request := ⟨⟨⟨10000,13952,3070,73660⟩,30428373265940480,1051954539834997⟩,145,2,1,256983,31⟩

theorem cover2195 : Cover (Triangular src2195) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2196 : Request := ⟨⟨⟨690,963,208,4935⟩,9921631092736,23724874690⟩,0,2,1,256983,32⟩

theorem cover2196 : Cover (Triangular src2196) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2197 : Request := ⟨⟨⟨825,1151,260,5471⟩,17518948515840,50057971890⟩,1,2,1,256983,32⟩

theorem cover2197 : Cover (Triangular src2197) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2198 : Request := ⟨⟨⟨825,1151,253,5720⟩,17161575202816,49010625289⟩,2,2,1,256983,32⟩

theorem cover2198 : Cover (Triangular src2198) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2199 : Request := ⟨⟨⟨825,1151,253,5911⟩,17161575202816,49010625289⟩,3,2,1,256983,32⟩

theorem cover2199 : Cover (Triangular src2199) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2200 : Request := ⟨⟨⟨1000,1395,307,6821⟩,30557599170560,105715278267⟩,4,2,1,256983,32⟩

theorem cover2200 : Cover (Triangular src2200) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2201 : Request := ⟨⟨⟨1000,1395,307,7195⟩,30557599170560,105715278267⟩,6,2,1,256983,32⟩

theorem cover2201 : Cover (Triangular src2201) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2202 : Request := ⟨⟨⟨1200,1674,368,8814⟩,52718727069696,218807905514⟩,10,2,1,256983,32⟩

theorem cover2202 : Cover (Triangular src2202) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2203 : Request := ⟨⟨⟨2100,2930,645,15395⟩,282396798484480,2051392203643⟩,25,2,1,256983,32⟩

theorem cover2203 : Cover (Triangular src2203) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2204 : Request := ⟨⟨⟨4800,6697,1512,33561⟩,3433136573644800,57008284046562⟩,65,2,1,256983,32⟩

theorem cover2204 : Cover (Triangular src2204) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2205 : Request := ⟨⟨⟨6900,9626,2118,51685⟩,9997036108906496,238415548481346⟩,110,2,1,256983,32⟩

theorem cover2205 : Cover (Triangular src2205) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2206 : Request := ⟨⟨⟨10000,13952,3150,69637⟩,31027650042265600,1073212809809009⟩,145,2,1,256983,32⟩

theorem cover2206 : Cover (Triangular src2206) 2579 2433 [2434, 2439, 2451, 2482, 2562, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2207 : Request := ⟨⟨⟨690,963,212,4633⟩,10065769922560,24078187611⟩,0,2,1,256983,33⟩

theorem cover2207 : Cover (Triangular src2207) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2208 : Request := ⟨⟨⟨690,963,212,4803⟩,10065769922560,24078187611⟩,1,2,1,256983,33⟩

theorem cover2208 : Cover (Triangular src2208) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2209 : Request := ⟨⟨⟨690,962,212,4960⟩,10065769922560,23997864317⟩,2,2,1,256983,33⟩

theorem cover2209 : Cover (Triangular src2209) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2210 : Request := ⟨⟨⟨825,1151,253,5712⟩,17161575202816,49010625289⟩,3,2,1,256983,33⟩

theorem cover2210 : Cover (Triangular src2210) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2211 : Request := ⟨⟨⟨825,1151,253,5900⟩,17161575202816,49010625289⟩,4,2,1,256983,33⟩

theorem cover2211 : Cover (Triangular src2211) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical10. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2212 : Request := ⟨⟨⟨1000,1395,307,7346⟩,30557599170560,105715278267⟩,8,2,1,256983,33⟩

theorem cover2212 : Cover (Triangular src2212) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2213 : Request := ⟨⟨⟨1200,1674,368,8498⟩,52718727069696,218807905514⟩,10,2,1,256983,33⟩

theorem cover2213 : Cover (Triangular src2213) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2214 : Request := ⟨⟨⟨1450,2023,445,10637⟩,92998964346880,466511127281⟩,16,2,1,256983,33⟩

theorem cover2214 : Cover (Triangular src2214) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2215 : Request := ⟨⟨⟨2100,2930,645,14845⟩,282396798484480,2051392203643⟩,25,2,1,256983,33⟩

theorem cover2215 : Cover (Triangular src2215) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2216 : Request := ⟨⟨⟨4800,6697,1474,33006⟩,3367547627110400,55891290082931⟩,65,2,1,256983,33⟩

theorem cover2216 : Cover (Triangular src2216) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2217 : Request := ⟨⟨⟨6900,9626,2118,49728⟩,9997036108906496,238415548481346⟩,110,2,1,256983,33⟩

theorem cover2217 : Cover (Triangular src2217) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2218 : Request := ⟨⟨⟨560,781,172,3955⟩,5388141854720,10440670587⟩,0,2,1,256983,34⟩

theorem cover2218 : Cover (Triangular src2218) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2219 : Request := ⟨⟨⟨690,963,212,4661⟩,10065769922560,24078187611⟩,1,2,1,256983,34⟩

theorem cover2219 : Cover (Triangular src2219) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2220 : Request := ⟨⟨⟨690,962,212,4799⟩,10065769922560,23997864317⟩,2,2,1,256983,34⟩

theorem cover2220 : Cover (Triangular src2220) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2221 : Request := ⟨⟨⟨825,1151,253,5546⟩,17161575202816,49010625289⟩,3,2,1,256983,34⟩

theorem cover2221 : Cover (Triangular src2221) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2222 : Request := ⟨⟨⟨825,1151,253,5712⟩,17161575202816,49010625289⟩,4,2,1,256983,34⟩

theorem cover2222 : Cover (Triangular src2222) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2223 : Request := ⟨⟨⟨1000,1395,307,6745⟩,30557599170560,105715278267⟩,6,2,1,256983,34⟩

theorem cover2223 : Cover (Triangular src2223) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2224 : Request := ⟨⟨⟨1000,1395,307,7095⟩,30557599170560,105715278267⟩,8,2,1,256983,34⟩

theorem cover2224 : Cover (Triangular src2224) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2225 : Request := ⟨⟨⟨1450,2023,445,10275⟩,92998964346880,466511127281⟩,16,2,1,256983,34⟩

theorem cover2225 : Cover (Triangular src2225) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2226 : Request := ⟨⟨⟨2100,2930,662,14170⟩,288013660979200,2093261903519⟩,25,2,1,256983,34⟩

theorem cover2226 : Cover (Triangular src2226) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2227 : Request := ⟨⟨⟨3200,4464,982,23157⟩,997767489781760,11036007960531⟩,50,2,1,256983,34⟩

theorem cover2227 : Cover (Triangular src2227) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2228 : Request := ⟨⟨⟨8300,11579,2615,58807⟩,17745461310914560,509301798386539⟩,145,2,1,256983,34⟩

theorem cover2228 : Cover (Triangular src2228) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2229 : Request := ⟨⟨⟨560,781,169,3946⟩,5316921262080,10299257375⟩,0,2,1,256983,35⟩

theorem cover2229 : Cover (Triangular src2229) 2579 2433 [2440, 2463, 2531, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2230 : Request := ⟨⟨⟨690,963,217,4487⟩,10244384358400,24516657294⟩,1,2,1,256983,35⟩

theorem cover2230 : Cover (Triangular src2230) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2231 : Request := ⟨⟨⟨690,962,212,4664⟩,10065769922560,23997864317⟩,2,2,1,256983,35⟩

theorem cover2231 : Cover (Triangular src2231) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2232 : Request := ⟨⟨⟨690,962,212,4834⟩,10065769922560,23997864317⟩,3,2,1,256983,35⟩

theorem cover2232 : Cover (Triangular src2232) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2233 : Request := ⟨⟨⟨825,1151,253,5554⟩,17161575202816,49010625289⟩,4,2,1,256983,35⟩

theorem cover2233 : Cover (Triangular src2233) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2234 : Request := ⟨⟨⟨825,1151,253,5903⟩,17161575202816,49010625289⟩,6,2,1,256983,35⟩

theorem cover2234 : Cover (Triangular src2234) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2235 : Request := ⟨⟨⟨1000,1395,315,7144⟩,31157463285760,107844841957⟩,10,2,1,256983,35⟩

theorem cover2235 : Cover (Triangular src2235) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2236 : Request := ⟨⟨⟨1450,2023,457,9815⟩,94890063298560,476245648464⟩,16,2,1,256983,35⟩

theorem cover2236 : Cover (Triangular src2236) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2237 : Request := ⟨⟨⟨2100,2929,645,15195⟩,282396798484480,2049139102608⟩,32,2,1,256983,35⟩

theorem cover2237 : Cover (Triangular src2237) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2238 : Request := ⟨⟨⟨3950,5510,1244,27356⟩,1913299978158080,26129827888718⟩,65,2,1,256983,35⟩

theorem cover2238 : Cover (Triangular src2238) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2239 : Request := ⟨⟨⟨10000,13950,3070,72425⟩,30428373265940480,1051468979452278⟩,190,2,1,256983,35⟩

theorem cover2239 : Cover (Triangular src2239) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2240 : Request := ⟨⟨⟨560,781,172,3740⟩,5388141854720,10440670587⟩,0,2,1,256983,36⟩

theorem cover2240 : Cover (Triangular src2240) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2241 : Request := ⟨⟨⟨560,781,172,3903⟩,5388141854720,10440670587⟩,1,2,1,256983,36⟩

theorem cover2241 : Cover (Triangular src2241) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2242 : Request := ⟨⟨⟨690,962,217,4494⟩,10244384358400,24434817260⟩,2,2,1,256983,36⟩

theorem cover2242 : Cover (Triangular src2242) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2243 : Request := ⟨⟨⟨690,962,212,4702⟩,10065769922560,23997864317⟩,3,2,1,256983,36⟩

theorem cover2243 : Cover (Triangular src2243) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2244 : Request := ⟨⟨⟨690,962,212,4875⟩,10065769922560,23997864317⟩,4,2,1,256983,36⟩

theorem cover2244 : Cover (Triangular src2244) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2245 : Request := ⟨⟨⟨825,1151,253,5733⟩,17161575202816,49010625289⟩,6,2,1,256983,36⟩

theorem cover2245 : Cover (Triangular src2245) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2246 : Request := ⟨⟨⟨1000,1395,307,7039⟩,30557599170560,105715278267⟩,10,2,1,256983,36⟩

theorem cover2246 : Cover (Triangular src2246) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical11. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2247 : Request := ⟨⟨⟨1750,2441,551,12100⟩,166595992223744,1008217465165⟩,25,2,1,256983,36⟩

theorem cover2247 : Cover (Triangular src2247) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2248 : Request := ⟨⟨⟨2600,3627,819,17637⟩,546063062138880,4910333421859⟩,40,2,1,256983,36⟩

theorem cover2248 : Cover (Triangular src2248) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2249 : Request := ⟨⟨⟨5700,7951,1796,40426⟩,5749327563587584,113288194826317⟩,110,2,1,256983,36⟩

theorem cover2249 : Cover (Triangular src2249) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2250 : Request := ⟨⟨⟨10000,13950,3070,70265⟩,30428373265940480,1051468979452278⟩,190,2,1,256983,36⟩

theorem cover2250 : Cover (Triangular src2250) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2251 : Request := ⟨⟨⟨470,655,144,3318⟩,3184589537280,5168862572⟩,0,2,1,256983,37⟩

theorem cover2251 : Cover (Triangular src2251) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2252 : Request := ⟨⟨⟨560,781,172,3803⟩,5388141854720,10440670587⟩,1,2,1,256983,37⟩

theorem cover2252 : Cover (Triangular src2252) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2253 : Request := ⟨⟨⟨560,781,172,3974⟩,5388141854720,10440670587⟩,2,2,1,256983,37⟩

theorem cover2253 : Cover (Triangular src2253) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2254 : Request := ⟨⟨⟨690,962,208,4724⟩,9921631092736,23645774460⟩,3,2,1,256983,37⟩

theorem cover2254 : Cover (Triangular src2254) 2579 2433 [2438, 2456, 2507, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2255 : Request := ⟨⟨⟨690,962,212,4745⟩,10065769922560,23997864317⟩,4,2,1,256983,37⟩

theorem cover2255 : Cover (Triangular src2255) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2256 : Request := ⟨⟨⟨825,1151,253,5935⟩,17161575202816,49010625289⟩,8,2,1,256983,37⟩

theorem cover2256 : Cover (Triangular src2256) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2257 : Request := ⟨⟨⟨1200,1674,368,8586⟩,52718727069696,218807905514⟩,16,2,1,256983,37⟩

theorem cover2257 : Cover (Triangular src2257) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2258 : Request := ⟨⟨⟨2100,2929,662,14136⟩,288013660979200,2090961110089⟩,32,2,1,256983,37⟩

theorem cover2258 : Cover (Triangular src2258) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2259 : Request := ⟨⟨⟨5700,7951,1796,39314⟩,5749327563587584,113288194826317⟩,110,2,1,256983,37⟩

theorem cover2259 : Cover (Triangular src2259) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2260 : Request := ⟨⟨⟨6900,9625,2174,49346⟩,10196763128627200,243221551977378⟩,145,2,1,256983,37⟩

theorem cover2260 : Cover (Triangular src2260) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2261 : Request := ⟨⟨⟨10000,13950,3150,67261⟩,31027650042265600,1072717072025530⟩,190,2,1,256983,37⟩

theorem cover2261 : Cover (Triangular src2261) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2262 : Request := ⟨⟨⟨470,655,144,3234⟩,3184589537280,5168862572⟩,0,2,1,256983,38⟩

theorem cover2262 : Cover (Triangular src2262) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2263 : Request := ⟨⟨⟨560,781,169,3813⟩,5316921262080,10299257375⟩,1,2,1,256983,38⟩

theorem cover2263 : Cover (Triangular src2263) 2579 2433 [2440, 2463, 2531, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2264 : Request := ⟨⟨⟨560,781,172,3872⟩,5388141854720,10440670587⟩,2,2,1,256983,38⟩

theorem cover2264 : Cover (Triangular src2264) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2265 : Request := ⟨⟨⟨690,962,212,4489⟩,10065769922560,23997864317⟩,3,2,1,256983,38⟩

theorem cover2265 : Cover (Triangular src2265) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2266 : Request := ⟨⟨⟨690,962,208,4772⟩,9921631092736,23645774460⟩,4,2,1,256983,38⟩

theorem cover2266 : Cover (Triangular src2266) 2579 2433 [2438, 2456, 2507, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2267 : Request := ⟨⟨⟨690,962,212,4974⟩,10065769922560,23997864317⟩,6,2,1,256983,38⟩

theorem cover2267 : Cover (Triangular src2267) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2268 : Request := ⟨⟨⟨825,1151,253,5778⟩,17161575202816,49010625289⟩,8,2,1,256983,38⟩

theorem cover2268 : Cover (Triangular src2268) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2269 : Request := ⟨⟨⟨1200,1674,368,8362⟩,52718727069696,218807905514⟩,16,2,1,256983,38⟩

theorem cover2269 : Cover (Triangular src2269) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2270 : Request := ⟨⟨⟨1750,2441,551,11522⟩,166595992223744,1008217465165⟩,25,2,1,256983,38⟩

theorem cover2270 : Cover (Triangular src2270) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2271 : Request := ⟨⟨⟨2600,3627,819,18408⟩,546063062138880,4910333421859⟩,50,2,1,256983,38⟩

theorem cover2271 : Cover (Triangular src2271) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2272 : Request := ⟨⟨⟨6900,9625,2118,48910⟩,9997036108906496,238335796784464⟩,145,2,1,256983,38⟩

theorem cover2272 : Cover (Triangular src2272) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2273 : Request := ⟨⟨⟨470,655,144,3162⟩,3184589537280,5168862572⟩,0,2,1,256983,39⟩

theorem cover2273 : Cover (Triangular src2273) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2274 : Request := ⟨⟨⟨560,781,176,3599⟩,5482316038144,10627925923⟩,1,2,1,256983,39⟩

theorem cover2274 : Cover (Triangular src2274) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2275 : Request := ⟨⟨⟨560,781,172,3784⟩,5388141854720,10440670587⟩,2,2,1,256983,39⟩

theorem cover2275 : Cover (Triangular src2275) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2276 : Request := ⟨⟨⟨560,781,172,3948⟩,5388141854720,10440670587⟩,3,2,1,256983,39⟩

theorem cover2276 : Cover (Triangular src2276) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2277 : Request := ⟨⟨⟨690,962,212,4536⟩,10065769922560,23997864317⟩,4,2,1,256983,39⟩

theorem cover2277 : Cover (Triangular src2277) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2278 : Request := ⟨⟨⟨690,962,212,4847⟩,10065769922560,23997864317⟩,6,2,1,256983,39⟩

theorem cover2278 : Cover (Triangular src2278) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2279 : Request := ⟨⟨⟨825,1151,260,5893⟩,17518948515840,50057971890⟩,10,2,1,256983,39⟩

theorem cover2279 : Cover (Triangular src2279) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2280 : Request := ⟨⟨⟨1450,2022,445,10451⟩,92998964346880,465769321795⟩,25,2,1,256983,39⟩

theorem cover2280 : Cover (Triangular src2280) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2281 : Request := ⟨⟨⟨2100,2929,662,14755⟩,288013660979200,2090961110089⟩,40,2,1,256983,39⟩

theorem cover2281 : Cover (Triangular src2281) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical12. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2282 : Request := ⟨⟨⟨3950,5510,1213,28414⟩,1877062482395136,25622281045803⟩,85,2,1,256983,39⟩

theorem cover2282 : Cover (Triangular src2282) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2283 : Request := ⟨⟨⟨8300,11577,2548,59758⟩,17399709518790656,498847383098023⟩,190,2,1,256983,39⟩

theorem cover2283 : Cover (Triangular src2283) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2284 : Request := ⟨⟨⟨470,655,144,3098⟩,3184589537280,5168862572⟩,0,2,1,256983,40⟩

theorem cover2284 : Cover (Triangular src2284) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2285 : Request := ⟨⟨⟨470,655,144,3249⟩,3184589537280,5168862572⟩,1,2,1,256983,40⟩

theorem cover2285 : Cover (Triangular src2285) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2286 : Request := ⟨⟨⟨560,781,169,3801⟩,5316921262080,10299257375⟩,2,2,1,256983,40⟩

theorem cover2286 : Cover (Triangular src2286) 2579 2433 [2440, 2463, 2531, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2287 : Request := ⟨⟨⟨560,781,176,3810⟩,5482316038144,10627925923⟩,3,2,1,256983,40⟩

theorem cover2287 : Cover (Triangular src2287) 2579 2433 [2440, 2463, 2530, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2288 : Request := ⟨⟨⟨560,781,172,4030⟩,5388141854720,10440670587⟩,4,2,1,256983,40⟩

theorem cover2288 : Cover (Triangular src2288) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2289 : Request := ⟨⟨⟨690,962,212,4737⟩,10065769922560,23997864317⟩,6,2,1,256983,40⟩

theorem cover2289 : Cover (Triangular src2289) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2290 : Request := ⟨⟨⟨825,1151,260,5750⟩,17518948515840,50057971890⟩,10,2,1,256983,40⟩

theorem cover2290 : Cover (Triangular src2290) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2291 : Request := ⟨⟨⟨1200,1674,368,8655⟩,52718727069696,218807905514⟩,20,2,1,256983,40⟩

theorem cover2291 : Cover (Triangular src2291) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2292 : Request := ⟨⟨⟨2600,3627,798,17855⟩,535425056505856,4812227595495⟩,50,2,1,256983,40⟩

theorem cover2292 : Cover (Triangular src2292) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2293 : Request := ⟨⟨⟨4800,6695,1512,33870⟩,3433136573644800,56953438854149⟩,110,2,1,256983,40⟩

theorem cover2293 : Cover (Triangular src2293) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2294 : Request := ⟨⟨⟨10000,13948,3070,72807⟩,30428373265940480,1050983571587703⟩,245,2,1,256983,40⟩

theorem cover2294 : Cover (Triangular src2294) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2295 : Request := ⟨⟨⟨400,558,123,2816⟩,1971918995456,2734096379⟩,0,2,1,256983,41⟩

theorem cover2295 : Cover (Triangular src2295) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2296 : Request := ⟨⟨⟨470,655,144,3181⟩,3184589537280,5168862572⟩,1,2,1,256983,41⟩

theorem cover2296 : Cover (Triangular src2296) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2297 : Request := ⟨⟨⟨470,655,148,3295⟩,3250957582336,5279398867⟩,2,2,1,256983,41⟩

theorem cover2297 : Cover (Triangular src2297) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2298 : Request := ⟨⟨⟨560,781,172,3778⟩,5388141854720,10440670587⟩,3,2,1,256983,41⟩

theorem cover2298 : Cover (Triangular src2298) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2299 : Request := ⟨⟨⟨560,781,172,3937⟩,5388141854720,10440670587⟩,4,2,1,256983,41⟩

theorem cover2299 : Cover (Triangular src2299) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2300 : Request := ⟨⟨⟨690,962,212,4971⟩,10065769922560,23997864317⟩,8,2,1,256983,41⟩

theorem cover2300 : Cover (Triangular src2300) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2301 : Request := ⟨⟨⟨1000,1395,307,7215⟩,30557599170560,105715278267⟩,16,2,1,256983,41⟩

theorem cover2301 : Cover (Triangular src2301) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2302 : Request := ⟨⟨⟨1450,2022,445,9976⟩,92998964346880,465769321795⟩,25,2,1,256983,41⟩

theorem cover2302 : Cover (Triangular src2302) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2303 : Request := ⟨⟨⟨2100,2929,645,14337⟩,282396798484480,2049139102608⟩,40,2,1,256983,41⟩

theorem cover2303 : Cover (Triangular src2303) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2304 : Request := ⟨⟨⟨4800,6695,1474,33692⟩,3367547627110400,55837558620681⟩,110,2,1,256983,41⟩

theorem cover2304 : Cover (Triangular src2304) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2305 : Request := ⟨⟨⟨10000,13948,3150,69781⟩,31027650042265600,1072221490229155⟩,245,2,1,256983,41⟩

theorem cover2305 : Cover (Triangular src2305) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2306 : Request := ⟨⟨⟨325,453,100,2189⟩,1061047500800,1193036697⟩,0,2,1,256983,51⟩

theorem cover2306 : Cover (Triangular src2306) 2579 2433 [2445, 2488, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2307 : Request := ⟨⟨⟨400,558,123,2544⟩,1971918995456,2734096379⟩,1,2,1,256983,51⟩

theorem cover2307 : Cover (Triangular src2307) 2579 2433 [2443, 2477, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2308 : Request := ⟨⟨⟨400,558,120,2757⟩,1935519252480,2682384904⟩,2,2,1,256983,51⟩

theorem cover2308 : Cover (Triangular src2308) 2579 2433 [2443, 2477, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2309 : Request := ⟨⟨⟨400,558,123,2805⟩,1971918995456,2734096379⟩,3,2,1,256983,51⟩

theorem cover2309 : Cover (Triangular src2309) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2310 : Request := ⟨⟨⟨470,655,144,3112⟩,3184589537280,5168862572⟩,4,2,1,256983,51⟩

theorem cover2310 : Cover (Triangular src2310) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2311 : Request := ⟨⟨⟨470,655,144,3406⟩,3184589537280,5168862572⟩,6,2,1,256983,51⟩

theorem cover2311 : Cover (Triangular src2311) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2312 : Request := ⟨⟨⟨560,781,172,3893⟩,5388141854720,10440670587⟩,8,2,1,256983,51⟩

theorem cover2312 : Cover (Triangular src2312) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2313 : Request := ⟨⟨⟨690,962,217,4846⟩,10244384358400,24434817260⟩,13,2,1,256983,51⟩

theorem cover2313 : Cover (Triangular src2313) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2314 : Request := ⟨⟨⟨1000,1394,315,7278⟩,31157463285760,107596110457⟩,25,2,1,256983,51⟩

theorem cover2314 : Cover (Triangular src2314) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2315 : Request := ⟨⟨⟨2100,2928,662,15535⟩,288013660979200,2088662039796⟩,65,2,1,256983,51⟩

theorem cover2315 : Cover (Triangular src2315) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2316 : Request := ⟨⟨⟨5700,7948,1750,42285⟩,5637370734182400,110890906752819⟩,190,2,1,256983,51⟩

theorem cover2316 : Cover (Triangular src2316) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical13. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2317 : Request := ⟨⟨⟨1000,1395,301,28329⟩,30103476895744,104105680031⟩,0,3,1,385475,1⟩

theorem cover2317 : Cover (Triangular src2317) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2318 : Request := ⟨⟨⟨1000,1395,301,29915⟩,30103476895744,104105680031⟩,1,3,1,385475,1⟩

theorem cover2318 : Cover (Triangular src2318) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2319 : Request := ⟨⟨⟨1000,1395,296,32425⟩,29722184515584,102755930405⟩,2,3,1,385475,1⟩

theorem cover2319 : Cover (Triangular src2319) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2320 : Request := ⟨⟨⟨1200,1674,355,38163⟩,51296765214720,212765123946⟩,4,3,1,385475,1⟩

theorem cover2320 : Cover (Triangular src2320) 2579 2433 [2436, 2447, 2477, 2560, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2321 : Request := ⟨⟨⟨1450,2023,436,43388⟩,91566841790464,459151377566⟩,6,3,1,385475,1⟩

theorem cover2321 : Cover (Triangular src2321) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2322 : Request := ⟨⟨⟨1750,2442,527,50201⟩,161065121873920,975196209190⟩,8,3,1,385475,1⟩

theorem cover2322 : Cover (Triangular src2322) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2323 : Request := ⟨⟨⟨1750,2442,527,53481⟩,161065121873920,975196209190⟩,10,3,1,385475,1⟩

theorem cover2323 : Cover (Triangular src2323) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2324 : Request := ⟨⟨⟨2100,2930,632,62415⟩,278060332482560,2019119590628⟩,13,3,1,385475,1⟩

theorem cover2324 : Cover (Triangular src2324) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2325 : Request := ⟨⟨⟨3200,4465,963,87335⟩,983050615259136,10877088344236⟩,20,3,1,385475,1⟩

theorem cover2325 : Cover (Triangular src2325) 2579 2433 [2434, 2439, 2452, 2487, 2578, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2326 : Request := ⟨⟨⟨5700,7953,1716,165034⟩,5553838907981824,109428971647179⟩,50,3,1,385475,1⟩

theorem cover2326 : Cover (Triangular src2326) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2327 : Request := ⟨⟨⟨1000,1395,296,27818⟩,29722184515584,102755930405⟩,0,3,1,385475,2⟩

theorem cover2327 : Cover (Triangular src2327) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2328 : Request := ⟨⟨⟨1000,1395,301,28739⟩,30103476895744,104105680031⟩,1,3,1,385475,2⟩

theorem cover2328 : Cover (Triangular src2328) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2329 : Request := ⟨⟨⟨1000,1395,301,30442⟩,30103476895744,104105680031⟩,2,3,1,385475,2⟩

theorem cover2329 : Cover (Triangular src2329) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2330 : Request := ⟨⟨⟨1200,1674,361,35783⟩,51955677528064,215563369662⟩,4,3,1,385475,2⟩

theorem cover2330 : Cover (Triangular src2330) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2331 : Request := ⟨⟨⟨1450,2023,436,41688⟩,91566841790464,459151377566⟩,6,3,1,385475,2⟩

theorem cover2331 : Cover (Triangular src2331) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2332 : Request := ⟨⟨⟨1750,2442,527,51382⟩,161065121873920,975196209190⟩,10,3,1,385475,2⟩

theorem cover2332 : Cover (Triangular src2332) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2333 : Request := ⟨⟨⟨2100,2930,622,61388⟩,274699477319680,1994139134137⟩,13,3,1,385475,2⟩

theorem cover2333 : Cover (Triangular src2333) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2334 : Request := ⟨⟨⟨2600,3628,783,76682⟩,527755772952576,4745819470168⟩,20,3,1,385475,2⟩

theorem cover2334 : Cover (Triangular src2334) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2335 : Request := ⟨⟨⟨3200,4465,963,91195⟩,983050615259136,10877088344236⟩,25,3,1,385475,2⟩

theorem cover2335 : Cover (Triangular src2335) 2579 2433 [2434, 2439, 2452, 2486, 2576, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2336 : Request := ⟨⟨⟨4800,6698,1445,132834⟩,3317023033262080,55058665830093⟩,40,3,1,385475,2⟩

theorem cover2336 : Cover (Triangular src2336) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2337 : Request := ⟨⟨⟨10000,13953,3010,302198⟩,29974681586237440,1036125345444439⟩,110,3,1,385475,2⟩

theorem cover2337 : Cover (Triangular src2337) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2338 : Request := ⟨⟨⟨1000,1395,301,25009⟩,30103476895744,104105680031⟩,0,3,1,385475,4⟩

theorem cover2338 : Cover (Triangular src2338) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2339 : Request := ⟨⟨⟨1000,1395,301,26407⟩,30103476895744,104105680031⟩,1,3,1,385475,4⟩

theorem cover2339 : Cover (Triangular src2339) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2340 : Request := ⟨⟨⟨1450,2023,436,38316⟩,91566841790464,459151377566⟩,6,3,1,385475,4⟩

theorem cover2340 : Cover (Triangular src2340) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2341 : Request := ⟨⟨⟨1750,2442,527,47219⟩,161065121873920,975196209190⟩,10,3,1,385475,4⟩

theorem cover2341 : Cover (Triangular src2341) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2342 : Request := ⟨⟨⟨2600,3628,770,66453⟩,521059839508480,4684185417862⟩,16,3,1,385475,4⟩

theorem cover2342 : Cover (Triangular src2342) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2343 : Request := ⟨⟨⟨2100,2930,632,67645⟩,278060332482560,2019119590628⟩,20,3,1,385475,4⟩

theorem cover2343 : Cover (Triangular src2343) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2344 : Request := ⟨⟨⟨3950,5512,1189,92760⟩,1848744952463360,25255771038451⟩,25,3,1,385475,4⟩

theorem cover2344 : Cover (Triangular src2344) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2345 : Request := ⟨⟨⟨5700,7954,1716,133174⟩,5553838907981824,109473260530676⟩,40,3,1,385475,4⟩

theorem cover2345 : Cover (Triangular src2345) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2346 : Request := ⟨⟨⟨10000,13953,3010,277758⟩,29974681586237440,1036125345444439⟩,110,3,1,385475,4⟩

theorem cover2346 : Cover (Triangular src2346) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2347 : Request := ⟨⟨⟨1000,1395,296,24541⟩,29722184515584,102755930405⟩,0,3,1,385475,5⟩

theorem cover2347 : Cover (Triangular src2347) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2348 : Request := ⟨⟨⟨1000,1395,296,25938⟩,29722184515584,102755930405⟩,1,3,1,385475,5⟩

theorem cover2348 : Cover (Triangular src2348) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2349 : Request := ⟨⟨⟨1200,1674,361,28678⟩,51955677528064,215563369662⟩,2,3,1,385475,5⟩

theorem cover2349 : Cover (Triangular src2349) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2350 : Request := ⟨⟨⟨1200,1674,361,29999⟩,51955677528064,215563369662⟩,3,3,1,385475,5⟩

theorem cover2350 : Cover (Triangular src2350) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2351 : Request := ⟨⟨⟨1200,1674,361,31447⟩,51955677528064,215563369662⟩,4,3,1,385475,5⟩

theorem cover2351 : Cover (Triangular src2351) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical14. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2352 : Request := ⟨⟨⟨1200,1674,361,34809⟩,51955677528064,215563369662⟩,6,3,1,385475,5⟩

theorem cover2352 : Cover (Triangular src2352) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2353 : Request := ⟨⟨⟨1750,2442,518,43602⟩,158964379549696,962176592398⟩,8,3,1,385475,5⟩

theorem cover2353 : Cover (Triangular src2353) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2354 : Request := ⟨⟨⟨1750,2442,518,46506⟩,158964379549696,962176592398⟩,10,3,1,385475,5⟩

theorem cover2354 : Cover (Triangular src2354) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2355 : Request := ⟨⟨⟨2100,2930,632,48845⟩,278060332482560,2019119590628⟩,10,3,1,385475,5⟩

theorem cover2355 : Cover (Triangular src2355) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2356 : Request := ⟨⟨⟨3200,4465,963,80176⟩,983050615259136,10877088344236⟩,25,3,1,385475,5⟩

theorem cover2356 : Cover (Triangular src2356) 2579 2433 [2434, 2439, 2452, 2487, 2578, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2357 : Request := ⟨⟨⟨10000,13954,3010,231716⟩,29974681586237440,1036364370066239⟩,85,3,1,385475,5⟩

theorem cover2357 : Cover (Triangular src2357) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2358 : Request := ⟨⟨⟨1000,1395,301,22837⟩,30103476895744,104105680031⟩,0,3,1,385475,6⟩

theorem cover2358 : Cover (Triangular src2358) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2359 : Request := ⟨⟨⟨1200,1674,361,26232⟩,51955677528064,215563369662⟩,1,3,1,385475,6⟩

theorem cover2359 : Cover (Triangular src2359) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2360 : Request := ⟨⟨⟨1200,1674,355,28183⟩,51296765214720,212765123946⟩,2,3,1,385475,6⟩

theorem cover2360 : Cover (Triangular src2360) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2361 : Request := ⟨⟨⟨1200,1674,355,29506⟩,51296765214720,212765123946⟩,3,3,1,385475,6⟩

theorem cover2361 : Cover (Triangular src2361) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2362 : Request := ⟨⟨⟨1200,1674,355,30960⟩,51296765214720,212765123946⟩,4,3,1,385475,6⟩

theorem cover2362 : Cover (Triangular src2362) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2363 : Request := ⟨⟨⟨1750,2442,527,43115⟩,161065121873920,975196209190⟩,10,3,1,385475,6⟩

theorem cover2363 : Cover (Triangular src2363) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2364 : Request := ⟨⟨⟨3200,4465,963,70476⟩,983050615259136,10877088344236⟩,20,3,1,385475,6⟩

theorem cover2364 : Cover (Triangular src2364) 2579 2433 [2434, 2439, 2452, 2487, 2578, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2365 : Request := ⟨⟨⟨3950,5512,1189,92910⟩,1848744952463360,25255771038451⟩,32,3,1,385475,6⟩

theorem cover2365 : Cover (Triangular src2365) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2366 : Request := ⟨⟨⟨3200,4464,963,103277⟩,983050615259136,10869251283552⟩,40,3,1,385475,6⟩

theorem cover2366 : Cover (Triangular src2366) 2579 2433 [2434, 2439, 2452, 2487, 2578, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2367 : Request := ⟨⟨⟨5700,7953,1716,133129⟩,5553838907981824,109428971647179⟩,50,3,1,385475,6⟩

theorem cover2367 : Cover (Triangular src2367) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2368 : Request := ⟨⟨⟨8300,11581,2498,203970⟩,17139238515245056,491743896877039⟩,85,3,1,385475,6⟩

theorem cover2368 : Cover (Triangular src2368) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2369 : Request := ⟨⟨⟨1000,1395,301,21766⟩,30103476895744,104105680031⟩,0,3,1,385475,7⟩

theorem cover2369 : Cover (Triangular src2369) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2370 : Request := ⟨⟨⟨1200,1674,361,26103⟩,51955677528064,215563369662⟩,2,3,1,385475,7⟩

theorem cover2370 : Cover (Triangular src2370) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2371 : Request := ⟨⟨⟨1200,1674,361,28612⟩,51955677528064,215563369662⟩,4,3,1,385475,7⟩

theorem cover2371 : Cover (Triangular src2371) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2372 : Request := ⟨⟨⟨1750,2442,527,41091⟩,161065121873920,975196209190⟩,10,3,1,385475,7⟩

theorem cover2372 : Cover (Triangular src2372) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2373 : Request := ⟨⟨⟨2600,3628,770,58113⟩,521059839508480,4684185417862⟩,16,3,1,385475,7⟩

theorem cover2373 : Cover (Triangular src2373) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2374 : Request := ⟨⟨⟨3200,4465,963,72979⟩,983050615259136,10877088344236⟩,25,3,1,385475,7⟩

theorem cover2374 : Cover (Triangular src2374) 2579 2433 [2434, 2439, 2452, 2487, 2578, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2375 : Request := ⟨⟨⟨3200,4464,963,98379⟩,983050615259136,10869251283552⟩,40,3,1,385475,7⟩

theorem cover2375 : Cover (Triangular src2375) 2579 2433 [2434, 2439, 2452, 2487, 2578, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2376 : Request := ⟨⟨⟨6900,9628,2042,161912⟩,9722458861731840,231866079487253⟩,65,3,1,385475,7⟩

theorem cover2376 : Cover (Triangular src2376) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2377 : Request := ⟨⟨⟨10000,13953,3010,241767⟩,29974681586237440,1036125345444439⟩,110,3,1,385475,7⟩

theorem cover2377 : Cover (Triangular src2377) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2378 : Request := ⟨⟨⟨1000,1395,296,21348⟩,29722184515584,102755930405⟩,0,3,1,385475,8⟩

theorem cover2378 : Cover (Triangular src2378) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2379 : Request := ⟨⟨⟨1200,1674,361,23799⟩,51955677528064,215563369662⟩,1,3,1,385475,8⟩

theorem cover2379 : Cover (Triangular src2379) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2380 : Request := ⟨⟨⟨1200,1674,361,24838⟩,51955677528064,215563369662⟩,2,3,1,385475,8⟩

theorem cover2380 : Cover (Triangular src2380) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2381 : Request := ⟨⟨⟨1200,1674,361,27216⟩,51955677528064,215563369662⟩,4,3,1,385475,8⟩

theorem cover2381 : Cover (Triangular src2381) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2382 : Request := ⟨⟨⟨2100,2930,632,42322⟩,278060332482560,2019119590628⟩,10,3,1,385475,8⟩

theorem cover2382 : Cover (Triangular src2382) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2383 : Request := ⟨⟨⟨2600,3628,783,53653⟩,527755772952576,4745819470168⟩,16,3,1,385475,8⟩

theorem cover2383 : Cover (Triangular src2383) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2384 : Request := ⟨⟨⟨2600,3627,783,79089⟩,527755772952576,4741611634368⟩,32,3,1,385475,8⟩

theorem cover2384 : Cover (Triangular src2384) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2385 : Request := ⟨⟨⟨3950,5512,1189,84277⟩,1848744952463360,25255771038451⟩,32,3,1,385475,8⟩

theorem cover2385 : Cover (Triangular src2385) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2386 : Request := ⟨⟨⟨6900,9628,2077,148962⟩,9849424459857920,234966243278304⟩,65,3,1,385475,8⟩

theorem cover2386 : Cover (Triangular src2386) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical15. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2387 : Request := ⟨⟨⟨10000,13954,3010,200829⟩,29974681586237440,1036364370066239⟩,85,3,1,385475,8⟩

theorem cover2387 : Cover (Triangular src2387) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2388 : Request := ⟨⟨⟨1000,1395,301,19666⟩,30103476895744,104105680031⟩,0,3,1,385475,9⟩

theorem cover2388 : Cover (Triangular src2388) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2389 : Request := ⟨⟨⟨1000,1395,301,20750⟩,30103476895744,104105680031⟩,1,3,1,385475,9⟩

theorem cover2389 : Cover (Triangular src2389) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2390 : Request := ⟨⟨⟨1000,1395,301,21963⟩,30103476895744,104105680031⟩,2,3,1,385475,9⟩

theorem cover2390 : Cover (Triangular src2390) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2391 : Request := ⟨⟨⟨1200,1674,361,25838⟩,51955677528064,215563369662⟩,4,3,1,385475,9⟩

theorem cover2391 : Cover (Triangular src2391) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2392 : Request := ⟨⟨⟨1450,2023,436,30138⟩,91566841790464,459151377566⟩,6,3,1,385475,9⟩

theorem cover2392 : Cover (Triangular src2392) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2393 : Request := ⟨⟨⟨1750,2442,527,37114⟩,161065121873920,975196209190⟩,10,3,1,385475,9⟩

theorem cover2393 : Cover (Triangular src2393) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2394 : Request := ⟨⟨⟨2600,3628,770,52702⟩,521059839508480,4684185417862⟩,16,3,1,385475,9⟩

theorem cover2394 : Cover (Triangular src2394) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2395 : Request := ⟨⟨⟨3950,5512,1189,73088⟩,1848744952463360,25255771038451⟩,25,3,1,385475,9⟩

theorem cover2395 : Cover (Triangular src2395) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2396 : Request := ⟨⟨⟨4800,6698,1445,96099⟩,3317023033262080,55058665830093⟩,40,3,1,385475,9⟩

theorem cover2396 : Cover (Triangular src2396) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2397 : Request := ⟨⟨⟨4800,6697,1445,132965⟩,3317023033262080,55032215749682⟩,65,3,1,385475,9⟩

theorem cover2397 : Cover (Triangular src2397) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2398 : Request := ⟨⟨⟨10000,13953,3010,218381⟩,29974681586237440,1036125345444439⟩,110,3,1,385475,9⟩

theorem cover2398 : Cover (Triangular src2398) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2399 : Request := ⟨⟨⟨1000,1395,296,19285⟩,29722184515584,102755930405⟩,0,3,1,385475,10⟩

theorem cover2399 : Cover (Triangular src2399) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2400 : Request := ⟨⟨⟨1200,1674,361,21436⟩,51955677528064,215563369662⟩,1,3,1,385475,10⟩

theorem cover2400 : Cover (Triangular src2400) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2401 : Request := ⟨⟨⟨1200,1674,361,22361⟩,51955677528064,215563369662⟩,2,3,1,385475,10⟩

theorem cover2401 : Cover (Triangular src2401) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2402 : Request := ⟨⟨⟨1450,2023,436,26556⟩,91566841790464,459151377566⟩,4,3,1,385475,10⟩

theorem cover2402 : Cover (Triangular src2402) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2403 : Request := ⟨⟨⟨1750,2442,527,33052⟩,161065121873920,975196209190⟩,8,3,1,385475,10⟩

theorem cover2403 : Cover (Triangular src2403) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2404 : Request := ⟨⟨⟨2600,3628,783,48311⟩,527755772952576,4745819470168⟩,16,3,1,385475,10⟩

theorem cover2404 : Cover (Triangular src2404) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2405 : Request := ⟨⟨⟨4800,6698,1445,83742⟩,3317023033262080,55058665830093⟩,32,3,1,385475,10⟩

theorem cover2405 : Cover (Triangular src2405) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2406 : Request := ⟨⟨⟨6900,9628,2077,134098⟩,9849424459857920,234966243278304⟩,65,3,1,385475,10⟩

theorem cover2406 : Cover (Triangular src2406) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2407 : Request := ⟨⟨⟨5700,7952,1716,161769⟩,5553838907981824,109384694947514⟩,85,3,1,385475,10⟩

theorem cover2407 : Cover (Triangular src2407) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2408 : Request := ⟨⟨⟨10000,13954,3010,180933⟩,29974681586237440,1036364370066239⟩,85,3,1,385475,10⟩

theorem cover2408 : Cover (Triangular src2408) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2409 : Request := ⟨⟨⟨1000,1395,301,17633⟩,30103476895744,104105680031⟩,0,3,1,385475,11⟩

theorem cover2409 : Cover (Triangular src2409) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2410 : Request := ⟨⟨⟨1000,1395,301,18592⟩,30103476895744,104105680031⟩,1,3,1,385475,11⟩

theorem cover2410 : Cover (Triangular src2410) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2411 : Request := ⟨⟨⟨1000,1395,301,19665⟩,30103476895744,104105680031⟩,2,3,1,385475,11⟩

theorem cover2411 : Cover (Triangular src2411) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2412 : Request := ⟨⟨⟨1200,1674,361,23146⟩,51955677528064,215563369662⟩,4,3,1,385475,11⟩

theorem cover2412 : Cover (Triangular src2412) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2413 : Request := ⟨⟨⟨1750,2442,527,33255⟩,161065121873920,975196209190⟩,10,3,1,385475,11⟩

theorem cover2413 : Cover (Triangular src2413) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2414 : Request := ⟨⟨⟨2600,3628,783,45711⟩,527755772952576,4745819470168⟩,16,3,1,385475,11⟩

theorem cover2414 : Cover (Triangular src2414) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2415 : Request := ⟨⟨⟨3950,5512,1189,65626⟩,1848744952463360,25255771038451⟩,25,3,1,385475,11⟩

theorem cover2415 : Cover (Triangular src2415) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2416 : Request := ⟨⟨⟨4800,6698,1445,86194⟩,3317023033262080,55058665830093⟩,40,3,1,385475,11⟩

theorem cover2416 : Cover (Triangular src2416) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2417 : Request := ⟨⟨⟨5700,7952,1716,152669⟩,5553838907981824,109384694947514⟩,85,3,1,385475,11⟩

theorem cover2417 : Cover (Triangular src2417) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2418 : Request := ⟨⟨⟨6900,9626,2077,196129⟩,9849424459857920,234809190715807⟩,110,3,1,385475,11⟩

theorem cover2418 : Cover (Triangular src2418) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2419 : Request := ⟨⟨⟨10000,13953,3010,195671⟩,29974681586237440,1036125345444439⟩,110,3,1,385475,11⟩

theorem cover2419 : Cover (Triangular src2419) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2420 : Request := ⟨⟨⟨1000,1395,296,17294⟩,29722184515584,102755930405⟩,0,3,1,385475,12⟩

theorem cover2420 : Cover (Triangular src2420) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2421 : Request := ⟨⟨⟨1200,1674,361,19165⟩,51955677528064,215563369662⟩,1,3,1,385475,12⟩

theorem cover2421 : Cover (Triangular src2421) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

end Merged_CP_Batch_MidJoinStockPhysical8_9df7cf090c458c9f

-- merge9 module CP_Batch_MidJoinStockPhysical16_2220afc079cfa57b
section Merged_CP_Batch_MidJoinStockPhysical16_2220afc079cfa57b

/- Transported from Checkpoint.MidJoinStockPhysical16. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2422 : Request := ⟨⟨⟨1200,1674,361,19978⟩,51955677528064,215563369662⟩,2,3,1,385475,12⟩

theorem cover2422 : Cover (Triangular src2422) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2423 : Request := ⟨⟨⟨1200,1674,361,21839⟩,51955677528064,215563369662⟩,4,3,1,385475,12⟩

theorem cover2423 : Cover (Triangular src2423) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2424 : Request := ⟨⟨⟨1450,2023,436,27561⟩,91566841790464,459151377566⟩,8,3,1,385475,12⟩

theorem cover2424 : Cover (Triangular src2424) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2425 : Request := ⟨⟨⟨2100,2930,632,34079⟩,278060332482560,2019119590628⟩,10,3,1,385475,12⟩

theorem cover2425 : Cover (Triangular src2425) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2426 : Request := ⟨⟨⟨2600,3628,783,43170⟩,527755772952576,4745819470168⟩,16,3,1,385475,12⟩

theorem cover2426 : Cover (Triangular src2426) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2427 : Request := ⟨⟨⟨3950,5512,1213,66909⟩,1877062482395136,25652240151764⟩,32,3,1,385475,12⟩

theorem cover2427 : Cover (Triangular src2427) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2428 : Request := ⟨⟨⟨6900,9628,2077,119770⟩,9849424459857920,234966243278304⟩,65,3,1,385475,12⟩

theorem cover2428 : Cover (Triangular src2428) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2429 : Request := ⟨⟨⟨5700,7952,1716,143704⟩,5553838907981824,109384694947514⟩,85,3,1,385475,12⟩

theorem cover2429 : Cover (Triangular src2429) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2430 : Request := ⟨⟨⟨10000,13954,3010,161803⟩,29974681586237440,1036364370066239⟩,85,3,1,385475,12⟩

theorem cover2430 : Cover (Triangular src2430) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2431 : Request := ⟨⟨⟨1000,1395,301,15691⟩,30103476895744,104105680031⟩,0,3,1,385475,13⟩

theorem cover2431 : Cover (Triangular src2431) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2432 : Request := ⟨⟨⟨1000,1395,301,16526⟩,30103476895744,104105680031⟩,1,3,1,385475,13⟩

theorem cover2432 : Cover (Triangular src2432) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2433 : Request := ⟨⟨⟨1200,1674,368,18552⟩,52718727069696,218807905514⟩,2,3,1,385475,13⟩

theorem cover2433 : Cover (Triangular src2433) 2579 2433 [2436, 2446, 2473, 2546, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2434 : Request := ⟨⟨⟨1200,1674,361,19657⟩,51955677528064,215563369662⟩,3,3,1,385475,13⟩

theorem cover2434 : Cover (Triangular src2434) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2435 : Request := ⟨⟨⟨1450,2023,436,24026⟩,91566841790464,459151377566⟩,6,3,1,385475,13⟩

theorem cover2435 : Cover (Triangular src2435) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2436 : Request := ⟨⟨⟨1750,2442,527,29554⟩,161065121873920,975196209190⟩,10,3,1,385475,13⟩

theorem cover2436 : Cover (Triangular src2436) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2437 : Request := ⟨⟨⟨2600,3628,783,44114⟩,527755772952576,4745819470168⟩,20,3,1,385475,13⟩

theorem cover2437 : Cover (Triangular src2437) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2438 : Request := ⟨⟨⟨3200,4465,963,59521⟩,983050615259136,10877088344236⟩,32,3,1,385475,13⟩

theorem cover2438 : Cover (Triangular src2438) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2439 : Request := ⟨⟨⟨4800,6698,1445,76718⟩,3317023033262080,55058665830093⟩,40,3,1,385475,13⟩

theorem cover2439 : Cover (Triangular src2439) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2440 : Request := ⟨⟨⟨5700,7952,1716,134896⟩,5553838907981824,109384694947514⟩,85,3,1,385475,13⟩

theorem cover2440 : Cover (Triangular src2440) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2441 : Request := ⟨⟨⟨10000,13953,3010,173865⟩,29974681586237440,1036125345444439⟩,110,3,1,385475,13⟩

theorem cover2441 : Cover (Triangular src2441) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2442 : Request := ⟨⟨⟨1000,1395,301,14762⟩,30103476895744,104105680031⟩,0,3,1,385475,14⟩

theorem cover2442 : Cover (Triangular src2442) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2443 : Request := ⟨⟨⟨1000,1395,301,15535⟩,30103476895744,104105680031⟩,1,3,1,385475,14⟩

theorem cover2443 : Cover (Triangular src2443) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2444 : Request := ⟨⟨⟨1450,2023,445,19992⟩,92998964346880,466511127281⟩,3,3,1,385475,14⟩

theorem cover2444 : Cover (Triangular src2444) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2445 : Request := ⟨⟨⟨1450,2023,445,22168⟩,92998964346880,466511127281⟩,6,3,1,385475,14⟩

theorem cover2445 : Cover (Triangular src2445) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2446 : Request := ⟨⟨⟨1750,2442,527,27780⟩,161065121873920,975196209190⟩,10,3,1,385475,14⟩

theorem cover2446 : Cover (Triangular src2446) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2447 : Request := ⟨⟨⟨2100,2930,632,32500⟩,278060332482560,2019119590628⟩,13,3,1,385475,14⟩

theorem cover2447 : Cover (Triangular src2447) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2448 : Request := ⟨⟨⟨2100,2930,632,39443⟩,278060332482560,2019119590628⟩,20,3,1,385475,14⟩

theorem cover2448 : Cover (Triangular src2448) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2449 : Request := ⟨⟨⟨3200,4465,963,45754⟩,983050615259136,10877088344236⟩,20,3,1,385475,14⟩

theorem cover2449 : Cover (Triangular src2449) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2450 : Request := ⟨⟨⟨5700,7953,1716,86116⟩,5553838907981824,109428971647179⟩,50,3,1,385475,14⟩

theorem cover2450 : Cover (Triangular src2450) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2451 : Request := ⟨⟨⟨5700,7952,1716,126274⟩,5553838907981824,109384694947514⟩,85,3,1,385475,14⟩

theorem cover2451 : Cover (Triangular src2451) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2452 : Request := ⟨⟨⟨8300,11581,2498,131625⟩,17139238515245056,491743896877039⟩,85,3,1,385475,14⟩

theorem cover2452 : Cover (Triangular src2452) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2453 : Request := ⟨⟨⟨1000,1395,296,14495⟩,29722184515584,102755930405⟩,0,3,1,385475,15⟩

theorem cover2453 : Cover (Triangular src2453) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2454 : Request := ⟨⟨⟨1200,1674,368,15667⟩,52718727069696,218807905514⟩,1,3,1,385475,15⟩

theorem cover2454 : Cover (Triangular src2454) 2579 2433 [2436, 2446, 2473, 2547, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2455 : Request := ⟨⟨⟨1200,1674,361,16647⟩,51955677528064,215563369662⟩,2,3,1,385475,15⟩

theorem cover2455 : Cover (Triangular src2455) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2456 : Request := ⟨⟨⟨1200,1674,361,18127⟩,51955677528064,215563369662⟩,4,3,1,385475,15⟩

theorem cover2456 : Cover (Triangular src2456) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical17. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2457 : Request := ⟨⟨⟨1450,2023,445,22351⟩,92998964346880,466511127281⟩,8,3,1,385475,15⟩

theorem cover2457 : Cover (Triangular src2457) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2458 : Request := ⟨⟨⟨2100,2930,632,28440⟩,278060332482560,2019119590628⟩,10,3,1,385475,15⟩

theorem cover2458 : Cover (Triangular src2458) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2459 : Request := ⟨⟨⟨2100,2930,632,32940⟩,278060332482560,2019119590628⟩,16,3,1,385475,15⟩

theorem cover2459 : Cover (Triangular src2459) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2460 : Request := ⟨⟨⟨3200,4465,963,46443⟩,983050615259136,10877088344236⟩,25,3,1,385475,15⟩

theorem cover2460 : Cover (Triangular src2460) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2461 : Request := ⟨⟨⟨4800,6697,1445,75627⟩,3317023033262080,55032215749682⟩,50,3,1,385475,15⟩

theorem cover2461 : Cover (Triangular src2461) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2462 : Request := ⟨⟨⟨5700,7952,1716,117871⟩,5553838907981824,109384694947514⟩,85,3,1,385475,15⟩

theorem cover2462 : Cover (Triangular src2462) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2463 : Request := ⟨⟨⟨10000,13954,3070,132019⟩,30428373265940480,1052440252760428⟩,85,3,1,385475,15⟩

theorem cover2463 : Cover (Triangular src2463) 2579 2433 [2433, 2436, 2444, 2464, 2515, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2464 : Request := ⟨⟨⟨1000,1395,301,13011⟩,30103476895744,104105680031⟩,0,3,1,385475,16⟩

theorem cover2464 : Cover (Triangular src2464) 2579 2433 [2436, 2448, 2481, 2572, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2465 : Request := ⟨⟨⟨1000,1395,301,13664⟩,30103476895744,104105680031⟩,1,3,1,385475,16⟩

theorem cover2465 : Cover (Triangular src2465) 2579 2433 [2436, 2448, 2481, 2572, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2466 : Request := ⟨⟨⟨1200,1674,361,16978⟩,51955677528064,215563369662⟩,4,3,1,385475,16⟩

theorem cover2466 : Cover (Triangular src2466) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2467 : Request := ⟨⟨⟨1750,2442,527,24422⟩,161065121873920,975196209190⟩,10,3,1,385475,16⟩

theorem cover2467 : Cover (Triangular src2467) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2468 : Request := ⟨⟨⟨3200,4465,982,42450⟩,997767489781760,11043969901736⟩,25,3,1,385475,16⟩

theorem cover2468 : Cover (Triangular src2468) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2469 : Request := ⟨⟨⟨3200,4464,963,57229⟩,983050615259136,10869251283552⟩,40,3,1,385475,16⟩

theorem cover2469 : Cover (Triangular src2469) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2470 : Request := ⟨⟨⟨8300,11581,2498,115777⟩,17139238515245056,491743896877039⟩,85,3,1,385475,16⟩

theorem cover2470 : Cover (Triangular src2470) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2471 : Request := ⟨⟨⟨6900,9626,2077,140521⟩,9849424459857920,234809190715807⟩,110,3,1,385475,16⟩

theorem cover2471 : Cover (Triangular src2471) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2472 : Request := ⟨⟨⟨10000,13953,3010,143548⟩,29974681586237440,1036125345444439⟩,110,3,1,385475,16⟩

theorem cover2472 : Cover (Triangular src2472) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2473 : Request := ⟨⟨⟨1000,1395,301,12199⟩,30103476895744,104105680031⟩,0,3,1,385475,17⟩

theorem cover2473 : Cover (Triangular src2473) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2474 : Request := ⟨⟨⟨1000,1395,301,12793⟩,30103476895744,104105680031⟩,1,3,1,385475,17⟩

theorem cover2474 : Cover (Triangular src2474) 2579 2433 [2436, 2448, 2481, 2572, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2475 : Request := ⟨⟨⟨1200,1674,361,14649⟩,51955677528064,215563369662⟩,2,3,1,385475,17⟩

theorem cover2475 : Cover (Triangular src2475) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2476 : Request := ⟨⟨⟨1200,1674,368,15461⟩,52718727069696,218807905514⟩,4,3,1,385475,17⟩

theorem cover2476 : Cover (Triangular src2476) 2579 2433 [2436, 2446, 2474, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2477 : Request := ⟨⟨⟨1450,2023,445,18090⟩,92998964346880,466511127281⟩,6,3,1,385475,17⟩

theorem cover2477 : Cover (Triangular src2477) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2478 : Request := ⟨⟨⟨1750,2442,527,22857⟩,161065121873920,975196209190⟩,10,3,1,385475,17⟩

theorem cover2478 : Cover (Triangular src2478) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2479 : Request := ⟨⟨⟨2600,3628,783,34112⟩,527755772952576,4745819470168⟩,20,3,1,385475,17⟩

theorem cover2479 : Cover (Triangular src2479) 2579 2433 [2434, 2440, 2456, 2498, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2480 : Request := ⟨⟨⟨3950,5511,1213,53370⟩,1877062482395136,25637257621145⟩,40,3,1,385475,17⟩

theorem cover2480 : Cover (Triangular src2480) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2481 : Request := ⟨⟨⟨5700,7952,1716,101884⟩,5553838907981824,109384694947514⟩,85,3,1,385475,17⟩

theorem cover2481 : Cover (Triangular src2481) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2482 : Request := ⟨⟨⟨10000,13953,3070,130391⟩,30428373265940480,1052197377228338⟩,110,3,1,385475,17⟩

theorem cover2482 : Cover (Triangular src2482) 2579 2433 [2433, 2436, 2444, 2464, 2515, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2483 : Request := ⟨⟨⟨825,1151,253,10172⟩,17161575202816,49010625289⟩,0,3,1,385475,18⟩

theorem cover2483 : Cover (Triangular src2483) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2484 : Request := ⟨⟨⟨1200,1674,368,12863⟩,52718727069696,218807905514⟩,1,3,1,385475,18⟩

theorem cover2484 : Cover (Triangular src2484) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2485 : Request := ⟨⟨⟨1200,1674,361,13734⟩,51955677528064,215563369662⟩,2,3,1,385475,18⟩

theorem cover2485 : Cover (Triangular src2485) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2486 : Request := ⟨⟨⟨1200,1674,361,14850⟩,51955677528064,215563369662⟩,4,3,1,385475,18⟩

theorem cover2486 : Cover (Triangular src2486) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2487 : Request := ⟨⟨⟨1750,2442,537,20773⟩,163381988556800,989573241440⟩,10,3,1,385475,18⟩

theorem cover2487 : Cover (Triangular src2487) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2488 : Request := ⟨⟨⟨3950,5512,1213,45041⟩,1877062482395136,25652240151764⟩,32,3,1,385475,18⟩

theorem cover2488 : Cover (Triangular src2488) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2489 : Request := ⟨⟨⟨4800,6697,1474,71730⟩,3367547627110400,55891290082931⟩,65,3,1,385475,18⟩

theorem cover2489 : Cover (Triangular src2489) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2490 : Request := ⟨⟨⟨8300,11581,2548,98175⟩,17399709518790656,499402661779949⟩,85,3,1,385475,18⟩

theorem cover2490 : Cover (Triangular src2490) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2491 : Request := ⟨⟨⟨6900,9626,2077,120560⟩,9849424459857920,234809190715807⟩,110,3,1,385475,18⟩

theorem cover2491 : Cover (Triangular src2491) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical18. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2492 : Request := ⟨⟨⟨825,1151,253,9473⟩,17161575202816,49010625289⟩,0,3,1,385475,19⟩

theorem cover2492 : Cover (Triangular src2492) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2493 : Request := ⟨⟨⟨1200,1674,368,12057⟩,52718727069696,218807905514⟩,1,3,1,385475,19⟩

theorem cover2493 : Cover (Triangular src2493) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2494 : Request := ⟨⟨⟨1200,1674,361,12882⟩,51955677528064,215563369662⟩,2,3,1,385475,19⟩

theorem cover2494 : Cover (Triangular src2494) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2495 : Request := ⟨⟨⟨1200,1674,361,13885⟩,51955677528064,215563369662⟩,4,3,1,385475,19⟩

theorem cover2495 : Cover (Triangular src2495) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2496 : Request := ⟨⟨⟨1450,2023,445,16822⟩,92998964346880,466511127281⟩,8,3,1,385475,19⟩

theorem cover2496 : Cover (Triangular src2496) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2497 : Request := ⟨⟨⟨2100,2930,632,25136⟩,278060332482560,2019119590628⟩,16,3,1,385475,19⟩

theorem cover2497 : Cover (Triangular src2497) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2498 : Request := ⟨⟨⟨3200,4465,963,35776⟩,983050615259136,10877088344236⟩,25,3,1,385475,19⟩

theorem cover2498 : Cover (Triangular src2498) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2499 : Request := ⟨⟨⟨3200,4464,963,45826⟩,983050615259136,10869251283552⟩,40,3,1,385475,19⟩

theorem cover2499 : Cover (Triangular src2499) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2500 : Request := ⟨⟨⟨6900,9628,2118,74261⟩,9997036108906496,238575106344005⟩,65,3,1,385475,19⟩

theorem cover2500 : Cover (Triangular src2500) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2501 : Request := ⟨⟨⟨5700,7952,1716,87312⟩,5553838907981824,109384694947514⟩,85,3,1,385475,19⟩

theorem cover2501 : Cover (Triangular src2501) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2502 : Request := ⟨⟨⟨6900,9626,2077,111310⟩,9849424459857920,234809190715807⟩,110,3,1,385475,19⟩

theorem cover2502 : Cover (Triangular src2502) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2503 : Request := ⟨⟨⟨1000,1395,301,10070⟩,30103476895744,104105680031⟩,0,3,1,385475,20⟩

theorem cover2503 : Cover (Triangular src2503) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2504 : Request := ⟨⟨⟨1000,1395,301,10502⟩,30103476895744,104105680031⟩,1,3,1,385475,20⟩

theorem cover2504 : Cover (Triangular src2504) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2505 : Request := ⟨⟨⟨1000,1395,301,10982⟩,30103476895744,104105680031⟩,2,3,1,385475,20⟩

theorem cover2505 : Cover (Triangular src2505) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2506 : Request := ⟨⟨⟨1200,1674,361,12993⟩,51955677528064,215563369662⟩,4,3,1,385475,20⟩

theorem cover2506 : Cover (Triangular src2506) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2507 : Request := ⟨⟨⟨1450,2023,445,15677⟩,92998964346880,466511127281⟩,8,3,1,385475,20⟩

theorem cover2507 : Cover (Triangular src2507) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2508 : Request := ⟨⟨⟨2100,2930,645,22630⟩,282396798484480,2051392203643⟩,16,3,1,385475,20⟩

theorem cover2508 : Cover (Triangular src2508) 2579 2433 [2435, 2442, 2461, 2511, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2509 : Request := ⟨⟨⟨2600,3628,798,29546⟩,535425056505856,4816500515660⟩,25,3,1,385475,20⟩

theorem cover2509 : Cover (Triangular src2509) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2510 : Request := ⟨⟨⟨3200,4464,963,42475⟩,983050615259136,10869251283552⟩,40,3,1,385475,20⟩

theorem cover2510 : Cover (Triangular src2510) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2511 : Request := ⟨⟨⟨5700,7953,1750,63647⟩,5637370734182400,111115710437454⟩,65,3,1,385475,20⟩

theorem cover2511 : Cover (Triangular src2511) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2512 : Request := ⟨⟨⟨6900,9626,2077,102643⟩,9849424459857920,234809190715807⟩,110,3,1,385475,20⟩

theorem cover2512 : Cover (Triangular src2512) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2513 : Request := ⟨⟨⟨10000,13953,3010,109760⟩,29974681586237440,1036125345444439⟩,110,3,1,385475,20⟩

theorem cover2513 : Cover (Triangular src2513) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2514 : Request := ⟨⟨⟨1000,1395,301,9475⟩,30103476895744,104105680031⟩,0,3,1,385475,21⟩

theorem cover2514 : Cover (Triangular src2514) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2515 : Request := ⟨⟨⟨1000,1395,301,9858⟩,30103476895744,104105680031⟩,1,3,1,385475,21⟩

theorem cover2515 : Cover (Triangular src2515) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2516 : Request := ⟨⟨⟨1000,1395,301,10284⟩,30103476895744,104105680031⟩,2,3,1,385475,21⟩

theorem cover2516 : Cover (Triangular src2516) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2517 : Request := ⟨⟨⟨1200,1674,368,11351⟩,52718727069696,218807905514⟩,3,3,1,385475,21⟩

theorem cover2517 : Cover (Triangular src2517) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2518 : Request := ⟨⟨⟨1200,1674,361,12179⟩,51955677528064,215563369662⟩,4,3,1,385475,21⟩

theorem cover2518 : Cover (Triangular src2518) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2519 : Request := ⟨⟨⟨1450,2023,445,14641⟩,92998964346880,466511127281⟩,8,3,1,385475,21⟩

theorem cover2519 : Cover (Triangular src2519) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2520 : Request := ⟨⟨⟨2600,3628,798,27515⟩,535425056505856,4816500515660⟩,25,3,1,385475,21⟩

theorem cover2520 : Cover (Triangular src2520) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2521 : Request := ⟨⟨⟨5700,7953,1750,59334⟩,5637370734182400,111115710437454⟩,65,3,1,385475,21⟩

theorem cover2521 : Cover (Triangular src2521) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2522 : Request := ⟨⟨⟨6900,9626,2077,94628⟩,9849424459857920,234809190715807⟩,110,3,1,385475,21⟩

theorem cover2522 : Cover (Triangular src2522) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2523 : Request := ⟨⟨⟨10000,13953,3010,102836⟩,29974681586237440,1036125345444439⟩,110,3,1,385475,21⟩

theorem cover2523 : Cover (Triangular src2523) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2524 : Request := ⟨⟨⟨8300,11579,2498,124806⟩,17139238515245056,491470625461013⟩,145,3,1,385475,21⟩

theorem cover2524 : Cover (Triangular src2524) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2525 : Request := ⟨⟨⟨825,1151,248,8042⟩,16903818182656,48256472894⟩,0,3,1,385475,22⟩

theorem cover2525 : Cover (Triangular src2525) 2579 2433 [2437, 2451, 2491, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2526 : Request := ⟨⟨⟨1000,1395,301,9279⟩,30103476895744,104105680031⟩,1,3,1,385475,22⟩

theorem cover2526 : Cover (Triangular src2526) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical19. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2527 : Request := ⟨⟨⟨1000,1395,301,9655⟩,30103476895744,104105680031⟩,2,3,1,385475,22⟩

theorem cover2527 : Cover (Triangular src2527) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2528 : Request := ⟨⟨⟨1200,1674,368,10680⟩,52718727069696,218807905514⟩,3,3,1,385475,22⟩

theorem cover2528 : Cover (Triangular src2528) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2529 : Request := ⟨⟨⟨1200,1674,368,11023⟩,52718727069696,218807905514⟩,4,3,1,385475,22⟩

theorem cover2529 : Cover (Triangular src2529) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2530 : Request := ⟨⟨⟨1450,2023,445,13715⟩,92998964346880,466511127281⟩,8,3,1,385475,22⟩

theorem cover2530 : Cover (Triangular src2530) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2531 : Request := ⟨⟨⟨2600,3628,798,25698⟩,535425056505856,4816500515660⟩,25,3,1,385475,22⟩

theorem cover2531 : Cover (Triangular src2531) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2532 : Request := ⟨⟨⟨5700,7953,1750,55476⟩,5637370734182400,111115710437454⟩,65,3,1,385475,22⟩

theorem cover2532 : Cover (Triangular src2532) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2533 : Request := ⟨⟨⟨6900,9626,2077,87320⟩,9849424459857920,234809190715807⟩,110,3,1,385475,22⟩

theorem cover2533 : Cover (Triangular src2533) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2534 : Request := ⟨⟨⟨10000,13953,3010,96583⟩,29974681586237440,1036125345444439⟩,110,3,1,385475,22⟩

theorem cover2534 : Cover (Triangular src2534) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2535 : Request := ⟨⟨⟨8300,11579,2498,114528⟩,17139238515245056,491470625461013⟩,145,3,1,385475,22⟩

theorem cover2535 : Cover (Triangular src2535) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2536 : Request := ⟨⟨⟨1000,1395,307,8170⟩,30557599170560,105715278267⟩,0,3,1,385475,23⟩

theorem cover2536 : Cover (Triangular src2536) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2537 : Request := ⟨⟨⟨1000,1395,307,8450⟩,30557599170560,105715278267⟩,1,3,1,385475,23⟩

theorem cover2537 : Cover (Triangular src2537) 2579 2433 [2436, 2447, 2477, 2560, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2538 : Request := ⟨⟨⟨1000,1395,301,9094⟩,30103476895744,104105680031⟩,2,3,1,385475,23⟩

theorem cover2538 : Cover (Triangular src2538) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2539 : Request := ⟨⟨⟨1200,1674,368,10390⟩,52718727069696,218807905514⟩,4,3,1,385475,23⟩

theorem cover2539 : Cover (Triangular src2539) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2540 : Request := ⟨⟨⟨1450,2023,445,12899⟩,92998964346880,466511127281⟩,8,3,1,385475,23⟩

theorem cover2540 : Cover (Triangular src2540) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2541 : Request := ⟨⟨⟨2100,2930,645,20119⟩,282396798484480,2051392203643⟩,20,3,1,385475,23⟩

theorem cover2541 : Cover (Triangular src2541) 2579 2433 [2435, 2442, 2461, 2511, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2542 : Request := ⟨⟨⟨4800,6697,1474,42722⟩,3367547627110400,55891290082931⟩,50,3,1,385475,23⟩

theorem cover2542 : Cover (Triangular src2542) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2543 : Request := ⟨⟨⟨4800,6697,1474,48812⟩,3367547627110400,55891290082931⟩,65,3,1,385475,23⟩

theorem cover2543 : Cover (Triangular src2543) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2544 : Request := ⟨⟨⟨6900,9626,2077,80758⟩,9849424459857920,234809190715807⟩,110,3,1,385475,23⟩

theorem cover2544 : Cover (Triangular src2544) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2545 : Request := ⟨⟨⟨10000,13953,3070,87388⟩,30428373265940480,1052197377228338⟩,110,3,1,385475,23⟩

theorem cover2545 : Cover (Triangular src2545) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2546 : Request := ⟨⟨⟨8300,11579,2498,105277⟩,17139238515245056,491470625461013⟩,145,3,1,385475,23⟩

theorem cover2546 : Cover (Triangular src2546) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2547 : Request := ⟨⟨⟨825,1151,248,7156⟩,16903818182656,48256472894⟩,0,3,1,385475,24⟩

theorem cover2547 : Cover (Triangular src2547) 2579 2433 [2437, 2451, 2491, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2548 : Request := ⟨⟨⟨1000,1395,307,8014⟩,30557599170560,105715278267⟩,1,3,1,385475,24⟩

theorem cover2548 : Cover (Triangular src2548) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2549 : Request := ⟨⟨⟨1000,1395,301,8600⟩,30103476895744,104105680031⟩,2,3,1,385475,24⟩

theorem cover2549 : Cover (Triangular src2549) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2550 : Request := ⟨⟨⟨1200,1674,368,9837⟩,52718727069696,218807905514⟩,4,3,1,385475,24⟩

theorem cover2550 : Cover (Triangular src2550) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2551 : Request := ⟨⟨⟨1450,2023,445,12186⟩,92998964346880,466511127281⟩,8,3,1,385475,24⟩

theorem cover2551 : Cover (Triangular src2551) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2552 : Request := ⟨⟨⟨2100,2930,645,18896⟩,282396798484480,2051392203643⟩,20,3,1,385475,24⟩

theorem cover2552 : Cover (Triangular src2552) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2553 : Request := ⟨⟨⟨5700,7953,1750,49097⟩,5637370734182400,111115710437454⟩,65,3,1,385475,24⟩

theorem cover2553 : Cover (Triangular src2553) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2554 : Request := ⟨⟨⟨6900,9626,2118,71278⟩,9997036108906496,238415548481346⟩,110,3,1,385475,24⟩

theorem cover2554 : Cover (Triangular src2554) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2555 : Request := ⟨⟨⟨8300,11580,2548,75105⟩,17399709518790656,499263802703202⟩,110,3,1,385475,24⟩

theorem cover2555 : Cover (Triangular src2555) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2556 : Request := ⟨⟨⟨10000,13953,3070,82687⟩,30428373265940480,1052197377228338⟩,110,3,1,385475,24⟩

theorem cover2556 : Cover (Triangular src2556) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2557 : Request := ⟨⟨⟨8300,11579,2498,97084⟩,17139238515245056,491470625461013⟩,145,3,1,385475,24⟩

theorem cover2557 : Cover (Triangular src2557) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2558 : Request := ⟨⟨⟨690,963,208,6159⟩,9921631092736,23724874690⟩,0,3,1,385475,25⟩

theorem cover2558 : Cover (Triangular src2558) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2559 : Request := ⟨⟨⟨825,1151,248,7085⟩,16903818182656,48256472894⟩,1,3,1,385475,25⟩

theorem cover2559 : Cover (Triangular src2559) 2579 2433 [2437, 2451, 2491, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2560 : Request := ⟨⟨⟨1000,1395,301,8762⟩,30103476895744,104105680031⟩,4,3,1,385475,25⟩

theorem cover2560 : Cover (Triangular src2560) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2561 : Request := ⟨⟨⟨1200,1674,368,10494⟩,52718727069696,218807905514⟩,8,3,1,385475,25⟩

theorem cover2561 : Cover (Triangular src2561) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical20. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2562 : Request := ⟨⟨⟨2100,2930,645,17840⟩,282396798484480,2051392203643⟩,20,3,1,385475,25⟩

theorem cover2562 : Cover (Triangular src2562) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2563 : Request := ⟨⟨⟨3950,5511,1213,34683⟩,1877062482395136,25637257621145⟩,50,3,1,385475,25⟩

theorem cover2563 : Cover (Triangular src2563) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2564 : Request := ⟨⟨⟨5700,7952,1750,53152⟩,5637370734182400,111070724916873⟩,85,3,1,385475,25⟩

theorem cover2564 : Cover (Triangular src2564) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2565 : Request := ⟨⟨⟨6900,9626,2118,66480⟩,9997036108906496,238415548481346⟩,110,3,1,385475,25⟩

theorem cover2565 : Cover (Triangular src2565) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2566 : Request := ⟨⟨⟨10000,13953,3070,78624⟩,30428373265940480,1052197377228338⟩,110,3,1,385475,25⟩

theorem cover2566 : Cover (Triangular src2566) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2567 : Request := ⟨⟨⟨8300,11579,2498,89937⟩,17139238515245056,491470625461013⟩,145,3,1,385475,25⟩

theorem cover2567 : Cover (Triangular src2567) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2568 : Request := ⟨⟨⟨690,963,212,5631⟩,10065769922560,24078187611⟩,0,3,1,385475,26⟩

theorem cover2568 : Cover (Triangular src2568) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2569 : Request := ⟨⟨⟨825,1151,248,6735⟩,16903818182656,48256472894⟩,1,3,1,385475,26⟩

theorem cover2569 : Cover (Triangular src2569) 2579 2433 [2437, 2451, 2491, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2570 : Request := ⟨⟨⟨825,1151,253,6739⟩,17161575202816,49010625289⟩,2,3,1,385475,26⟩

theorem cover2570 : Cover (Triangular src2570) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2571 : Request := ⟨⟨⟨1000,1395,301,8042⟩,30103476895744,104105680031⟩,3,3,1,385475,26⟩

theorem cover2571 : Cover (Triangular src2571) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2572 : Request := ⟨⟨⟨1000,1395,301,8314⟩,30103476895744,104105680031⟩,4,3,1,385475,26⟩

theorem cover2572 : Cover (Triangular src2572) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2573 : Request := ⟨⟨⟨1000,1395,307,8579⟩,30557599170560,105715278267⟩,6,3,1,385475,26⟩

theorem cover2573 : Cover (Triangular src2573) 2579 2433 [2436, 2447, 2477, 2560, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2574 : Request := ⟨⟨⟨1200,1674,368,9938⟩,52718727069696,218807905514⟩,8,3,1,385475,26⟩

theorem cover2574 : Cover (Triangular src2574) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2575 : Request := ⟨⟨⟨2100,2930,645,16937⟩,282396798484480,2051392203643⟩,20,3,1,385475,26⟩

theorem cover2575 : Cover (Triangular src2575) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2576 : Request := ⟨⟨⟨4800,6697,1474,40526⟩,3367547627110400,55891290082931⟩,65,3,1,385475,26⟩

theorem cover2576 : Cover (Triangular src2576) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2577 : Request := ⟨⟨⟨8300,11579,2548,79433⟩,17399709518790656,499124969898998⟩,145,3,1,385475,26⟩

theorem cover2577 : Cover (Triangular src2577) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2578 : Request := ⟨⟨⟨10000,13952,3070,84043⟩,30428373265940480,1051954539834997⟩,145,3,1,385475,26⟩

theorem cover2578 : Cover (Triangular src2578) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2579 : Request := ⟨⟨⟨690,963,212,5371⟩,10065769922560,24078187611⟩,0,3,1,385475,27⟩

theorem cover2579 : Cover (Triangular src2579) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2580 : Request := ⟨⟨⟨825,1151,248,6435⟩,16903818182656,48256472894⟩,1,3,1,385475,27⟩

theorem cover2580 : Cover (Triangular src2580) 2579 2433 [2437, 2452, 2494, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2581 : Request := ⟨⟨⟨825,1151,248,6686⟩,16903818182656,48256472894⟩,2,3,1,385475,27⟩

theorem cover2581 : Cover (Triangular src2581) 2579 2433 [2437, 2451, 2491, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2582 : Request := ⟨⟨⟨1000,1395,301,7931⟩,30103476895744,104105680031⟩,4,3,1,385475,27⟩

theorem cover2582 : Cover (Triangular src2582) 2579 2433 [2437, 2451, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2583 : Request := ⟨⟨⟨1000,1395,307,8145⟩,30557599170560,105715278267⟩,6,3,1,385475,27⟩

theorem cover2583 : Cover (Triangular src2583) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2584 : Request := ⟨⟨⟨1200,1674,368,9466⟩,52718727069696,218807905514⟩,8,3,1,385475,27⟩

theorem cover2584 : Cover (Triangular src2584) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2585 : Request := ⟨⟨⟨1450,2023,445,11760⟩,92998964346880,466511127281⟩,13,3,1,385475,27⟩

theorem cover2585 : Cover (Triangular src2585) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2586 : Request := ⟨⟨⟨2600,3627,783,22153⟩,527755772952576,4741611634368⟩,32,3,1,385475,27⟩

theorem cover2586 : Cover (Triangular src2586) 2579 2433 [2435, 2442, 2461, 2511, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2587 : Request := ⟨⟨⟨4800,6697,1474,38535⟩,3367547627110400,55891290082931⟩,65,3,1,385475,27⟩

theorem cover2587 : Cover (Triangular src2587) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2588 : Request := ⟨⟨⟨8300,11579,2548,74611⟩,17399709518790656,499124969898998⟩,145,3,1,385475,27⟩

theorem cover2588 : Cover (Triangular src2588) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2589 : Request := ⟨⟨⟨10000,13952,3070,79951⟩,30428373265940480,1051954539834997⟩,145,3,1,385475,27⟩

theorem cover2589 : Cover (Triangular src2589) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2590 : Request := ⟨⟨⟨690,963,212,5150⟩,10065769922560,24078187611⟩,0,3,1,385475,28⟩

theorem cover2590 : Cover (Triangular src2590) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2591 : Request := ⟨⟨⟨825,1151,253,5961⟩,17161575202816,49010625289⟩,1,3,1,385475,28⟩

theorem cover2591 : Cover (Triangular src2591) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2592 : Request := ⟨⟨⟨825,1151,248,6399⟩,16903818182656,48256472894⟩,2,3,1,385475,28⟩

theorem cover2592 : Cover (Triangular src2592) 2579 2433 [2437, 2451, 2491, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2593 : Request := ⟨⟨⟨825,1151,253,6387⟩,17161575202816,49010625289⟩,3,3,1,385475,28⟩

theorem cover2593 : Cover (Triangular src2593) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2594 : Request := ⟨⟨⟨825,1151,253,6640⟩,17161575202816,49010625289⟩,4,3,1,385475,28⟩

theorem cover2594 : Cover (Triangular src2594) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2595 : Request := ⟨⟨⟨1000,1395,307,7779⟩,30557599170560,105715278267⟩,6,3,1,385475,28⟩

theorem cover2595 : Cover (Triangular src2595) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2596 : Request := ⟨⟨⟨1200,1674,368,9067⟩,52718727069696,218807905514⟩,8,3,1,385475,28⟩

theorem cover2596 : Cover (Triangular src2596) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical21. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2597 : Request := ⟨⟨⟨1450,2023,445,11237⟩,92998964346880,466511127281⟩,13,3,1,385475,28⟩

theorem cover2597 : Cover (Triangular src2597) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2598 : Request := ⟨⟨⟨2600,3627,798,20294⟩,535425056505856,4812227595495⟩,32,3,1,385475,28⟩

theorem cover2598 : Cover (Triangular src2598) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2599 : Request := ⟨⟨⟨8300,11579,2548,70582⟩,17399709518790656,499124969898998⟩,145,3,1,385475,28⟩

theorem cover2599 : Cover (Triangular src2599) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2600 : Request := ⟨⟨⟨10000,13952,3070,76493⟩,30428373265940480,1051954539834997⟩,145,3,1,385475,28⟩

theorem cover2600 : Cover (Triangular src2600) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2601 : Request := ⟨⟨⟨690,963,212,4963⟩,10065769922560,24078187611⟩,0,3,1,385475,29⟩

theorem cover2601 : Cover (Triangular src2601) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2602 : Request := ⟨⟨⟨690,963,212,5162⟩,10065769922560,24078187611⟩,1,3,1,385475,29⟩

theorem cover2602 : Cover (Triangular src2602) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2603 : Request := ⟨⟨⟨825,1151,253,5938⟩,17161575202816,49010625289⟩,2,3,1,385475,29⟩

theorem cover2603 : Cover (Triangular src2603) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2604 : Request := ⟨⟨⟨825,1151,253,6136⟩,17161575202816,49010625289⟩,3,3,1,385475,29⟩

theorem cover2604 : Cover (Triangular src2604) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2605 : Request := ⟨⟨⟨1000,1395,307,7470⟩,30557599170560,105715278267⟩,6,3,1,385475,29⟩

theorem cover2605 : Cover (Triangular src2605) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2606 : Request := ⟨⟨⟨1450,2023,445,11489⟩,92998964346880,466511127281⟩,16,3,1,385475,29⟩

theorem cover2606 : Cover (Triangular src2606) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2607 : Request := ⟨⟨⟨2600,3627,798,19484⟩,535425056505856,4812227595495⟩,32,3,1,385475,29⟩

theorem cover2607 : Cover (Triangular src2607) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2608 : Request := ⟨⟨⟨4800,6696,1474,40432⟩,3367547627110400,55864419956306⟩,85,3,1,385475,29⟩

theorem cover2608 : Cover (Triangular src2608) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2609 : Request := ⟨⟨⟨5700,7952,1750,43331⟩,5637370734182400,111070724916873⟩,85,3,1,385475,29⟩

theorem cover2609 : Cover (Triangular src2609) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2610 : Request := ⟨⟨⟨6900,9626,2118,53622⟩,9997036108906496,238415548481346⟩,110,3,1,385475,29⟩

theorem cover2610 : Cover (Triangular src2610) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2611 : Request := ⟨⟨⟨10000,13952,3070,73566⟩,30428373265940480,1051954539834997⟩,145,3,1,385475,29⟩

theorem cover2611 : Cover (Triangular src2611) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2612 : Request := ⟨⟨⟨560,781,169,4378⟩,5316921262080,10299257375⟩,0,3,1,385475,30⟩

theorem cover2612 : Cover (Triangular src2612) 2579 2433 [2439, 2460, 2522, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2613 : Request := ⟨⟨⟨690,963,208,5140⟩,9921631092736,23724874690⟩,1,3,1,385475,30⟩

theorem cover2613 : Cover (Triangular src2613) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2614 : Request := ⟨⟨⟨690,962,208,5322⟩,9921631092736,23645774460⟩,2,3,1,385475,30⟩

theorem cover2614 : Cover (Triangular src2614) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2615 : Request := ⟨⟨⟨825,1151,253,6119⟩,17161575202816,49010625289⟩,4,3,1,385475,30⟩

theorem cover2615 : Cover (Triangular src2615) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2616 : Request := ⟨⟨⟨1000,1395,315,7111⟩,31157463285760,107844841957⟩,6,3,1,385475,30⟩

theorem cover2616 : Cover (Triangular src2616) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2617 : Request := ⟨⟨⟨1200,1674,378,8676⟩,53798525730816,223406703910⟩,10,3,1,385475,30⟩

theorem cover2617 : Cover (Triangular src2617) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2618 : Request := ⟨⟨⟨2100,2930,645,15397⟩,282396798484480,2051392203643⟩,25,3,1,385475,30⟩

theorem cover2618 : Cover (Triangular src2618) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2619 : Request := ⟨⟨⟨3950,5510,1213,30936⟩,1877062482395136,25622281045803⟩,65,3,1,385475,30⟩

theorem cover2619 : Cover (Triangular src2619) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2620 : Request := ⟨⟨⟨5700,7952,1796,41078⟩,5749327563587584,113334118485107⟩,85,3,1,385475,30⟩

theorem cover2620 : Cover (Triangular src2620) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2621 : Request := ⟨⟨⟨8300,11579,2548,64421⟩,17399709518790656,499124969898998⟩,145,3,1,385475,30⟩

theorem cover2621 : Cover (Triangular src2621) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2622 : Request := ⟨⟨⟨10000,13950,3070,80985⟩,30428373265940480,1051468979452278⟩,190,3,1,385475,30⟩

theorem cover2622 : Cover (Triangular src2622) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2623 : Request := ⟨⟨⟨560,781,172,4098⟩,5388141854720,10440670587⟩,0,3,1,385475,31⟩

theorem cover2623 : Cover (Triangular src2623) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2624 : Request := ⟨⟨⟨690,963,208,4972⟩,9921631092736,23724874690⟩,1,3,1,385475,31⟩

theorem cover2624 : Cover (Triangular src2624) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2625 : Request := ⟨⟨⟨690,962,208,5133⟩,9921631092736,23645774460⟩,2,3,1,385475,31⟩

theorem cover2625 : Cover (Triangular src2625) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2626 : Request := ⟨⟨⟨690,962,212,5173⟩,10065769922560,23997864317⟩,3,3,1,385475,31⟩

theorem cover2626 : Cover (Triangular src2626) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2627 : Request := ⟨⟨⟨825,1151,253,6326⟩,17161575202816,49010625289⟩,6,3,1,385475,31⟩

theorem cover2627 : Cover (Triangular src2627) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2628 : Request := ⟨⟨⟨1000,1395,307,7351⟩,30557599170560,105715278267⟩,8,3,1,385475,31⟩

theorem cover2628 : Cover (Triangular src2628) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2629 : Request := ⟨⟨⟨1450,2023,445,10645⟩,92998964346880,466511127281⟩,16,3,1,385475,31⟩

theorem cover2629 : Cover (Triangular src2629) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2630 : Request := ⟨⟨⟨2100,2929,645,16307⟩,282396798484480,2049139102608⟩,32,3,1,385475,31⟩

theorem cover2630 : Cover (Triangular src2630) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2631 : Request := ⟨⟨⟨3950,5510,1213,29777⟩,1877062482395136,25622281045803⟩,65,3,1,385475,31⟩

theorem cover2631 : Cover (Triangular src2631) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical22. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2632 : Request := ⟨⟨⟨5700,7951,1750,45806⟩,5637370734182400,111025751789870⟩,110,3,1,385475,31⟩

theorem cover2632 : Cover (Triangular src2632) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2633 : Request := ⟨⟨⟨8300,11579,2548,62058⟩,17399709518790656,499124969898998⟩,145,3,1,385475,31⟩

theorem cover2633 : Cover (Triangular src2633) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2634 : Request := ⟨⟨⟨560,781,176,3926⟩,5482316038144,10627925923⟩,0,3,1,385475,32⟩

theorem cover2634 : Cover (Triangular src2634) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2635 : Request := ⟨⟨⟨690,963,212,4691⟩,10065769922560,24078187611⟩,1,3,1,385475,32⟩

theorem cover2635 : Cover (Triangular src2635) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2636 : Request := ⟨⟨⟨690,962,208,4971⟩,9921631092736,23645774460⟩,2,3,1,385475,32⟩

theorem cover2636 : Cover (Triangular src2636) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2637 : Request := ⟨⟨⟨690,962,212,5206⟩,10065769922560,23997864317⟩,4,3,1,385475,32⟩

theorem cover2637 : Cover (Triangular src2637) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2638 : Request := ⟨⟨⟨825,1151,253,6109⟩,17161575202816,49010625289⟩,6,3,1,385475,32⟩

theorem cover2638 : Cover (Triangular src2638) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2639 : Request := ⟨⟨⟨1000,1395,307,7512⟩,30557599170560,105715278267⟩,10,3,1,385475,32⟩

theorem cover2639 : Cover (Triangular src2639) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2640 : Request := ⟨⟨⟨1750,2441,537,13133⟩,163381988556800,988269431527⟩,25,3,1,385475,32⟩

theorem cover2640 : Cover (Triangular src2640) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2641 : Request := ⟨⟨⟨3950,5510,1213,28792⟩,1877062482395136,25622281045803⟩,65,3,1,385475,32⟩

theorem cover2641 : Cover (Triangular src2641) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2642 : Request := ⟨⟨⟨4800,6696,1512,35169⟩,3433136573644800,56980856955989⟩,85,3,1,385475,32⟩

theorem cover2642 : Cover (Triangular src2642) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2643 : Request := ⟨⟨⟨5700,7951,1750,44053⟩,5637370734182400,111025751789870⟩,110,3,1,385475,32⟩

theorem cover2643 : Cover (Triangular src2643) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2644 : Request := ⟨⟨⟨8300,11579,2548,60047⟩,17399709518790656,499124969898998⟩,145,3,1,385475,32⟩

theorem cover2644 : Cover (Triangular src2644) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2645 : Request := ⟨⟨⟨560,781,169,3964⟩,5316921262080,10299257375⟩,0,3,1,385475,33⟩

theorem cover2645 : Cover (Triangular src2645) 2579 2433 [2440, 2463, 2531, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2646 : Request := ⟨⟨⟨560,781,172,4034⟩,5388141854720,10440670587⟩,1,3,1,385475,33⟩

theorem cover2646 : Cover (Triangular src2646) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2647 : Request := ⟨⟨⟨690,962,212,4694⟩,10065769922560,23997864317⟩,2,3,1,385475,33⟩

theorem cover2647 : Cover (Triangular src2647) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2648 : Request := ⟨⟨⟨690,962,212,4857⟩,10065769922560,23997864317⟩,3,3,1,385475,33⟩

theorem cover2648 : Cover (Triangular src2648) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2649 : Request := ⟨⟨⟨690,962,212,5040⟩,10065769922560,23997864317⟩,4,3,1,385475,33⟩

theorem cover2649 : Cover (Triangular src2649) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2650 : Request := ⟨⟨⟨825,1151,253,5924⟩,17161575202816,49010625289⟩,6,3,1,385475,33⟩

theorem cover2650 : Cover (Triangular src2650) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2651 : Request := ⟨⟨⟨1000,1395,307,7276⟩,30557599170560,105715278267⟩,10,3,1,385475,33⟩

theorem cover2651 : Cover (Triangular src2651) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2652 : Request := ⟨⟨⟨1750,2441,537,12721⟩,163381988556800,988269431527⟩,25,3,1,385475,33⟩

theorem cover2652 : Cover (Triangular src2652) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2653 : Request := ⟨⟨⟨3950,5510,1244,27504⟩,1913299978158080,26129827888718⟩,65,3,1,385475,33⟩

theorem cover2653 : Cover (Triangular src2653) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2654 : Request := ⟨⟨⟨6900,9625,2118,53719⟩,9997036108906496,238335796784464⟩,145,3,1,385475,33⟩

theorem cover2654 : Cover (Triangular src2654) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2655 : Request := ⟨⟨⟨10000,13950,3070,72621⟩,30428373265940480,1051468979452278⟩,190,3,1,385475,33⟩

theorem cover2655 : Cover (Triangular src2655) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2656 : Request := ⟨⟨⟨470,655,144,3427⟩,3184589537280,5168862572⟩,0,3,1,385475,34⟩

theorem cover2656 : Cover (Triangular src2656) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2657 : Request := ⟨⟨⟨560,781,172,3923⟩,5388141854720,10440670587⟩,1,3,1,385475,34⟩

theorem cover2657 : Cover (Triangular src2657) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2658 : Request := ⟨⟨⟨690,962,208,4710⟩,9921631092736,23645774460⟩,2,3,1,385475,34⟩

theorem cover2658 : Cover (Triangular src2658) 2579 2433 [2438, 2456, 2507, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2659 : Request := ⟨⟨⟨690,962,212,4731⟩,10065769922560,23997864317⟩,3,3,1,385475,34⟩

theorem cover2659 : Cover (Triangular src2659) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2660 : Request := ⟨⟨⟨690,962,212,4897⟩,10065769922560,23997864317⟩,4,3,1,385475,34⟩

theorem cover2660 : Cover (Triangular src2660) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2661 : Request := ⟨⟨⟨825,1151,253,6130⟩,17161575202816,49010625289⟩,8,3,1,385475,34⟩

theorem cover2661 : Cover (Triangular src2661) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2662 : Request := ⟨⟨⟨1450,2023,457,10274⟩,94890063298560,476245648464⟩,20,3,1,385475,34⟩

theorem cover2662 : Cover (Triangular src2662) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2663 : Request := ⟨⟨⟨2600,3627,819,17750⟩,546063062138880,4910333421859⟩,40,3,1,385475,34⟩

theorem cover2663 : Cover (Triangular src2663) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2664 : Request := ⟨⟨⟨5700,7951,1750,41306⟩,5637370734182400,111025751789870⟩,110,3,1,385475,34⟩

theorem cover2664 : Cover (Triangular src2664) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2665 : Request := ⟨⟨⟨6900,9625,2118,51955⟩,9997036108906496,238335796784464⟩,145,3,1,385475,34⟩

theorem cover2665 : Cover (Triangular src2665) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2666 : Request := ⟨⟨⟨10000,13950,3070,70599⟩,30428373265940480,1051468979452278⟩,190,3,1,385475,34⟩

theorem cover2666 : Cover (Triangular src2666) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical23. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2667 : Request := ⟨⟨⟨470,655,144,3334⟩,3184589537280,5168862572⟩,0,3,1,385475,35⟩

theorem cover2667 : Cover (Triangular src2667) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2668 : Request := ⟨⟨⟨560,781,176,3783⟩,5482316038144,10627925923⟩,1,3,1,385475,35⟩

theorem cover2668 : Cover (Triangular src2668) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2669 : Request := ⟨⟨⟨560,781,176,3944⟩,5482316038144,10627925923⟩,2,3,1,385475,35⟩

theorem cover2669 : Cover (Triangular src2669) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2670 : Request := ⟨⟨⟨690,962,208,4752⟩,9921631092736,23645774460⟩,3,3,1,385475,35⟩

theorem cover2670 : Cover (Triangular src2670) 2579 2433 [2438, 2456, 2507, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2671 : Request := ⟨⟨⟨690,962,217,4715⟩,10244384358400,24434817260⟩,4,3,1,385475,35⟩

theorem cover2671 : Cover (Triangular src2671) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2672 : Request := ⟨⟨⟨825,1151,253,5957⟩,17161575202816,49010625289⟩,8,3,1,385475,35⟩

theorem cover2672 : Cover (Triangular src2672) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2673 : Request := ⟨⟨⟨1200,1674,368,8621⟩,52718727069696,218807905514⟩,16,3,1,385475,35⟩

theorem cover2673 : Cover (Triangular src2673) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2674 : Request := ⟨⟨⟨2100,2929,662,14231⟩,288013660979200,2090961110089⟩,32,3,1,385475,35⟩

theorem cover2674 : Cover (Triangular src2674) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2675 : Request := ⟨⟨⟨3200,4464,1008,23602⟩,1017717693874176,11262426748352⟩,65,3,1,385475,35⟩

theorem cover2675 : Cover (Triangular src2675) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2676 : Request := ⟨⟨⟨6900,9625,2118,50444⟩,9997036108906496,238335796784464⟩,145,3,1,385475,35⟩

theorem cover2676 : Cover (Triangular src2676) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2677 : Request := ⟨⟨⟨8300,11577,2615,62224⟩,17745461310914560,509018341309343⟩,190,3,1,385475,35⟩

theorem cover2677 : Cover (Triangular src2677) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2678 : Request := ⟨⟨⟨470,655,144,3254⟩,3184589537280,5168862572⟩,0,3,1,385475,36⟩

theorem cover2678 : Cover (Triangular src2678) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2679 : Request := ⟨⟨⟨560,781,172,3743⟩,5388141854720,10440670587⟩,1,3,1,385475,36⟩

theorem cover2679 : Cover (Triangular src2679) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2680 : Request := ⟨⟨⟨560,781,172,3894⟩,5388141854720,10440670587⟩,2,3,1,385475,36⟩

theorem cover2680 : Cover (Triangular src2680) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2681 : Request := ⟨⟨⟨560,781,172,4067⟩,5388141854720,10440670587⟩,3,3,1,385475,36⟩

theorem cover2681 : Cover (Triangular src2681) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2682 : Request := ⟨⟨⟨690,962,212,4993⟩,10065769922560,23997864317⟩,6,3,1,385475,36⟩

theorem cover2682 : Cover (Triangular src2682) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2683 : Request := ⟨⟨⟨825,1151,253,5808⟩,17161575202816,49010625289⟩,8,3,1,385475,36⟩

theorem cover2683 : Cover (Triangular src2683) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2684 : Request := ⟨⟨⟨1200,1674,368,8407⟩,52718727069696,218807905514⟩,16,3,1,385475,36⟩

theorem cover2684 : Cover (Triangular src2684) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2685 : Request := ⟨⟨⟨2100,2929,645,15460⟩,282396798484480,2049139102608⟩,40,3,1,385475,36⟩

theorem cover2685 : Cover (Triangular src2685) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2686 : Request := ⟨⟨⟨4800,6695,1474,36500⟩,3367547627110400,55837558620681⟩,110,3,1,385475,36⟩

theorem cover2686 : Cover (Triangular src2686) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2687 : Request := ⟨⟨⟨6900,9625,2118,49136⟩,9997036108906496,238335796784464⟩,145,3,1,385475,36⟩

theorem cover2687 : Cover (Triangular src2687) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2688 : Request := ⟨⟨⟨470,655,144,3183⟩,3184589537280,5168862572⟩,0,3,1,385475,37⟩

theorem cover2688 : Cover (Triangular src2688) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2689 : Request := ⟨⟨⟨470,655,144,3342⟩,3184589537280,5168862572⟩,1,3,1,385475,37⟩

theorem cover2689 : Cover (Triangular src2689) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2690 : Request := ⟨⟨⟨560,781,172,3808⟩,5388141854720,10440670587⟩,2,3,1,385475,37⟩

theorem cover2690 : Cover (Triangular src2690) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2691 : Request := ⟨⟨⟨560,781,172,3967⟩,5388141854720,10440670587⟩,3,3,1,385475,37⟩

theorem cover2691 : Cover (Triangular src2691) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2692 : Request := ⟨⟨⟨560,781,172,4149⟩,5388141854720,10440670587⟩,4,3,1,385475,37⟩

theorem cover2692 : Cover (Triangular src2692) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2693 : Request := ⟨⟨⟨690,962,212,4872⟩,10065769922560,23997864317⟩,6,3,1,385475,37⟩

theorem cover2693 : Cover (Triangular src2693) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2694 : Request := ⟨⟨⟨825,1151,253,6014⟩,17161575202816,49010625289⟩,10,3,1,385475,37⟩

theorem cover2694 : Cover (Triangular src2694) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2695 : Request := ⟨⟨⟨1450,2022,457,10320⟩,94890063298560,475487789910⟩,25,3,1,385475,37⟩

theorem cover2695 : Cover (Triangular src2695) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2696 : Request := ⟨⟨⟨3950,5510,1213,28530⟩,1877062482395136,25622281045803⟩,85,3,1,385475,37⟩

theorem cover2696 : Cover (Triangular src2696) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2697 : Request := ⟨⟨⟨8300,11577,2548,59997⟩,17399709518790656,498847383098023⟩,190,3,1,385475,37⟩

theorem cover2697 : Cover (Triangular src2697) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2698 : Request := ⟨⟨⟨10000,13948,3070,74971⟩,30428373265940480,1050983571587703⟩,245,3,1,385475,37⟩

theorem cover2698 : Cover (Triangular src2698) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2699 : Request := ⟨⟨⟨400,558,123,2895⟩,1971918995456,2734096379⟩,0,3,1,385475,38⟩

theorem cover2699 : Cover (Triangular src2699) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2700 : Request := ⟨⟨⟨470,655,144,3267⟩,3184589537280,5168862572⟩,1,3,1,385475,38⟩

theorem cover2700 : Cover (Triangular src2700) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2701 : Request := ⟨⟨⟨560,781,169,3983⟩,5316921262080,10299257375⟩,3,3,1,385475,38⟩

theorem cover2701 : Cover (Triangular src2701) 2579 2433 [2440, 2463, 2531, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

end Merged_CP_Batch_MidJoinStockPhysical16_2220afc079cfa57b

-- merge9 module CP_Batch_MidJoinStockPhysical24_fef36ac341316ebb
section Merged_CP_Batch_MidJoinStockPhysical24_fef36ac341316ebb

/- Transported from Checkpoint.MidJoinStockPhysical24. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2702 : Request := ⟨⟨⟨560,781,172,4047⟩,5388141854720,10440670587⟩,4,3,1,385475,38⟩

theorem cover2702 : Cover (Triangular src2702) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2703 : Request := ⟨⟨⟨690,962,212,4765⟩,10065769922560,23997864317⟩,6,3,1,385475,38⟩

theorem cover2703 : Cover (Triangular src2703) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2704 : Request := ⟨⟨⟨825,1151,260,5782⟩,17518948515840,50057971890⟩,10,3,1,385475,38⟩

theorem cover2704 : Cover (Triangular src2704) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2705 : Request := ⟨⟨⟨1000,1395,315,7305⟩,31157463285760,107844841957⟩,16,3,1,385475,38⟩

theorem cover2705 : Cover (Triangular src2705) 2579 2433 [2437, 2450, 2486, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2706 : Request := ⟨⟨⟨1750,2441,551,12145⟩,166595992223744,1008217465165⟩,32,3,1,385475,38⟩

theorem cover2706 : Cover (Triangular src2706) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2707 : Request := ⟨⟨⟨3950,5510,1213,27871⟩,1877062482395136,25622281045803⟩,85,3,1,385475,38⟩

theorem cover2707 : Cover (Triangular src2707) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2708 : Request := ⟨⟨⟨5700,7950,1796,42747⟩,5749327563587584,113242283843565⟩,145,3,1,385475,38⟩

theorem cover2708 : Cover (Triangular src2708) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2709 : Request := ⟨⟨⟨8300,11577,2615,57601⟩,17745461310914560,509018341309343⟩,190,3,1,385475,38⟩

theorem cover2709 : Cover (Triangular src2709) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2710 : Request := ⟨⟨⟨400,558,126,2805⟩,2007957766144,2785382344⟩,0,3,1,385475,39⟩

theorem cover2710 : Cover (Triangular src2710) 2579 2433 [2443, 2477, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2711 : Request := ⟨⟨⟨470,655,144,3201⟩,3184589537280,5168862572⟩,1,3,1,385475,39⟩

theorem cover2711 : Cover (Triangular src2711) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2712 : Request := ⟨⟨⟨470,655,144,3360⟩,3184589537280,5168862572⟩,2,3,1,385475,39⟩

theorem cover2712 : Cover (Triangular src2712) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2713 : Request := ⟨⟨⟨560,781,172,3802⟩,5388141854720,10440670587⟩,3,3,1,385475,39⟩

theorem cover2713 : Cover (Triangular src2713) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2714 : Request := ⟨⟨⟨560,781,172,3957⟩,5388141854720,10440670587⟩,4,3,1,385475,39⟩

theorem cover2714 : Cover (Triangular src2714) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2715 : Request := ⟨⟨⟨690,962,217,4926⟩,10244384358400,24434817260⟩,8,3,1,385475,39⟩

theorem cover2715 : Cover (Triangular src2715) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2716 : Request := ⟨⟨⟨1450,2022,457,9877⟩,94890063298560,475487789910⟩,25,3,1,385475,39⟩

theorem cover2716 : Cover (Triangular src2716) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2717 : Request := ⟨⟨⟨4800,6695,1474,33865⟩,3367547627110400,55837558620681⟩,110,3,1,385475,39⟩

theorem cover2717 : Cover (Triangular src2717) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2718 : Request := ⟨⟨⟨5700,7950,1750,42461⟩,5637370734182400,110980791054694⟩,145,3,1,385475,39⟩

theorem cover2718 : Cover (Triangular src2718) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2719 : Request := ⟨⟨⟨8300,11577,2548,57381⟩,17399709518790656,498847383098023⟩,190,3,1,385475,39⟩

theorem cover2719 : Cover (Triangular src2719) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2720 : Request := ⟨⟨⟨10000,13948,3150,70155⟩,31027650042265600,1072221490229155⟩,245,3,1,385475,39⟩

theorem cover2720 : Cover (Triangular src2720) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2721 : Request := ⟨⟨⟨400,558,123,2773⟩,1971918995456,2734096379⟩,0,3,1,385475,40⟩

theorem cover2721 : Cover (Triangular src2721) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2722 : Request := ⟨⟨⟨470,655,148,3101⟩,3250957582336,5279398867⟩,1,3,1,385475,40⟩

theorem cover2722 : Cover (Triangular src2722) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2723 : Request := ⟨⟨⟨470,655,148,3245⟩,3250957582336,5279398867⟩,2,3,1,385475,40⟩

theorem cover2723 : Cover (Triangular src2723) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2724 : Request := ⟨⟨⟨560,781,169,3825⟩,5316921262080,10299257375⟩,3,3,1,385475,40⟩

theorem cover2724 : Cover (Triangular src2724) 2579 2433 [2440, 2463, 2531, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2725 : Request := ⟨⟨⟨560,781,176,3831⟩,5482316038144,10627925923⟩,4,3,1,385475,40⟩

theorem cover2725 : Cover (Triangular src2725) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2726 : Request := ⟨⟨⟨690,962,212,4885⟩,10065769922560,23997864317⟩,8,3,1,385475,40⟩

theorem cover2726 : Cover (Triangular src2726) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2727 : Request := ⟨⟨⟨825,1151,253,6141⟩,17161575202816,49010625289⟩,13,3,1,385475,40⟩

theorem cover2727 : Cover (Triangular src2727) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2728 : Request := ⟨⟨⟨1200,1674,368,8326⟩,52718727069696,218807905514⟩,20,3,1,385475,40⟩

theorem cover2728 : Cover (Triangular src2728) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2729 : Request := ⟨⟨⟨1750,2441,551,12984⟩,166595992223744,1008217465165⟩,40,3,1,385475,40⟩

theorem cover2729 : Cover (Triangular src2729) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2730 : Request := ⟨⟨⟨5700,7950,1750,41488⟩,5637370734182400,110980791054694⟩,145,3,1,385475,40⟩

theorem cover2730 : Cover (Triangular src2730) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2731 : Request := ⟨⟨⟨6900,9623,2174,51596⟩,10196763128627200,243058712908678⟩,190,3,1,385475,40⟩

theorem cover2731 : Cover (Triangular src2731) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2732 : Request := ⟨⟨⟨400,558,126,2698⟩,2007957766144,2785382344⟩,0,3,1,385475,41⟩

theorem cover2732 : Cover (Triangular src2732) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2733 : Request := ⟨⟨⟨470,655,144,3089⟩,3184589537280,5168862572⟩,1,3,1,385475,41⟩

theorem cover2733 : Cover (Triangular src2733) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2734 : Request := ⟨⟨⟨470,655,144,3229⟩,3184589537280,5168862572⟩,2,3,1,385475,41⟩

theorem cover2734 : Cover (Triangular src2734) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2735 : Request := ⟨⟨⟨470,655,144,3389⟩,3184589537280,5168862572⟩,3,3,1,385475,41⟩

theorem cover2735 : Cover (Triangular src2735) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2736 : Request := ⟨⟨⟨560,781,172,3807⟩,5388141854720,10440670587⟩,4,3,1,385475,41⟩

theorem cover2736 : Cover (Triangular src2736) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical25. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2737 : Request := ⟨⟨⟨560,781,176,4080⟩,5482316038144,10627925923⟩,6,3,1,385475,41⟩

theorem cover2737 : Cover (Triangular src2737) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2738 : Request := ⟨⟨⟨690,962,217,5063⟩,10244384358400,24434817260⟩,10,3,1,385475,41⟩

theorem cover2738 : Cover (Triangular src2738) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2739 : Request := ⟨⟨⟨1000,1395,307,6953⟩,30557599170560,105715278267⟩,16,3,1,385475,41⟩

theorem cover2739 : Cover (Triangular src2739) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2740 : Request := ⟨⟨⟨1450,2022,457,10612⟩,94890063298560,475487789910⟩,32,3,1,385475,41⟩

theorem cover2740 : Cover (Triangular src2740) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2741 : Request := ⟨⟨⟨2600,3626,798,19305⟩,535425056505856,4807957255301⟩,65,3,1,385475,41⟩

theorem cover2741 : Cover (Triangular src2741) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2742 : Request := ⟨⟨⟨6900,9623,2174,50425⟩,10196763128627200,243058712908678⟩,190,3,1,385475,41⟩

theorem cover2742 : Cover (Triangular src2742) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2743 : Request := ⟨⟨⟨556,772,170,6768⟩,5255817068544,9968090926⟩,10,3,2,385474,2⟩

theorem cover2743 : Cover (Triangular src2743) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2744 : Request := ⟨⟨⟨556,772,170,6682⟩,5255817068544,9968090926⟩,10,3,2,385474,3⟩

theorem cover2744 : Cover (Triangular src2744) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2745 : Request := ⟨⟨⟨556,772,170,6596⟩,5255817068544,9968090926⟩,10,3,2,385474,4⟩

theorem cover2745 : Cover (Triangular src2745) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2746 : Request := ⟨⟨⟨556,772,170,6511⟩,5255817068544,9968090926⟩,10,3,2,385474,5⟩

theorem cover2746 : Cover (Triangular src2746) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2747 : Request := ⟨⟨⟨556,772,170,6427⟩,5255817068544,9968090926⟩,10,3,2,385474,6⟩

theorem cover2747 : Cover (Triangular src2747) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2748 : Request := ⟨⟨⟨556,772,170,6343⟩,5255817068544,9968090926⟩,10,3,2,385474,7⟩

theorem cover2748 : Cover (Triangular src2748) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2749 : Request := ⟨⟨⟨556,772,170,6261⟩,5255817068544,9968090926⟩,10,3,2,385474,8⟩

theorem cover2749 : Cover (Triangular src2749) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2750 : Request := ⟨⟨⟨556,772,170,6178⟩,5255817068544,9968090926⟩,10,3,2,385474,9⟩

theorem cover2750 : Cover (Triangular src2750) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2751 : Request := ⟨⟨⟨556,772,170,6097⟩,5255817068544,9968090926⟩,10,3,2,385474,10⟩

theorem cover2751 : Cover (Triangular src2751) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2752 : Request := ⟨⟨⟨556,772,170,6016⟩,5255817068544,9968090926⟩,10,3,2,385474,11⟩

theorem cover2752 : Cover (Triangular src2752) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2753 : Request := ⟨⟨⟨556,772,170,5936⟩,5255817068544,9968090926⟩,10,3,2,385474,12⟩

theorem cover2753 : Cover (Triangular src2753) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2754 : Request := ⟨⟨⟨556,772,170,5857⟩,5255817068544,9968090926⟩,10,3,2,385474,13⟩

theorem cover2754 : Cover (Triangular src2754) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2755 : Request := ⟨⟨⟨556,772,170,5779⟩,5255817068544,9968090926⟩,10,3,2,385474,14⟩

theorem cover2755 : Cover (Triangular src2755) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2756 : Request := ⟨⟨⟨556,772,170,5702⟩,5255817068544,9968090926⟩,10,3,2,385474,15⟩

theorem cover2756 : Cover (Triangular src2756) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2757 : Request := ⟨⟨⟨556,772,170,5625⟩,5255817068544,9968090926⟩,10,3,2,385474,16⟩

theorem cover2757 : Cover (Triangular src2757) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2758 : Request := ⟨⟨⟨556,772,170,5550⟩,5255817068544,9968090926⟩,10,3,2,385474,17⟩

theorem cover2758 : Cover (Triangular src2758) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2759 : Request := ⟨⟨⟨556,772,170,5475⟩,5255817068544,9968090926⟩,10,3,2,385474,18⟩

theorem cover2759 : Cover (Triangular src2759) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2760 : Request := ⟨⟨⟨556,772,170,5402⟩,5255817068544,9968090926⟩,10,3,2,385474,19⟩

theorem cover2760 : Cover (Triangular src2760) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2761 : Request := ⟨⟨⟨556,772,170,5329⟩,5255817068544,9968090926⟩,10,3,2,385474,20⟩

theorem cover2761 : Cover (Triangular src2761) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2762 : Request := ⟨⟨⟨556,772,170,5258⟩,5255817068544,9968090926⟩,10,3,2,385474,21⟩

theorem cover2762 : Cover (Triangular src2762) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2763 : Request := ⟨⟨⟨556,772,170,5187⟩,5255817068544,9968090926⟩,10,3,2,385474,22⟩

theorem cover2763 : Cover (Triangular src2763) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2764 : Request := ⟨⟨⟨556,772,170,5118⟩,5255817068544,9968090926⟩,10,3,2,385474,23⟩

theorem cover2764 : Cover (Triangular src2764) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2765 : Request := ⟨⟨⟨556,772,170,5050⟩,5255817068544,9968090926⟩,10,3,2,385474,24⟩

theorem cover2765 : Cover (Triangular src2765) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2766 : Request := ⟨⟨⟨556,772,170,4983⟩,5255817068544,9968090926⟩,10,3,2,385474,25⟩

theorem cover2766 : Cover (Triangular src2766) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2767 : Request := ⟨⟨⟨556,772,170,4918⟩,5255817068544,9968090926⟩,10,3,2,385474,26⟩

theorem cover2767 : Cover (Triangular src2767) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2768 : Request := ⟨⟨⟨556,772,170,4853⟩,5255817068544,9968090926⟩,10,3,2,385474,27⟩

theorem cover2768 : Cover (Triangular src2768) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2769 : Request := ⟨⟨⟨556,772,170,4790⟩,5255817068544,9968090926⟩,10,3,2,385474,28⟩

theorem cover2769 : Cover (Triangular src2769) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2770 : Request := ⟨⟨⟨556,772,170,4729⟩,5255817068544,9968090926⟩,10,3,2,385474,29⟩

theorem cover2770 : Cover (Triangular src2770) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2771 : Request := ⟨⟨⟨556,772,170,4668⟩,5255817068544,9968090926⟩,10,3,2,385474,30⟩

theorem cover2771 : Cover (Triangular src2771) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical26. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2772 : Request := ⟨⟨⟨556,772,170,4609⟩,5255817068544,9968090926⟩,10,3,2,385474,31⟩

theorem cover2772 : Cover (Triangular src2772) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2773 : Request := ⟨⟨⟨556,772,170,4552⟩,5255817068544,9968090926⟩,10,3,2,385474,32⟩

theorem cover2773 : Cover (Triangular src2773) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2774 : Request := ⟨⟨⟨556,772,170,4496⟩,5255817068544,9968090926⟩,10,3,2,385474,33⟩

theorem cover2774 : Cover (Triangular src2774) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2775 : Request := ⟨⟨⟨556,772,170,4441⟩,5255817068544,9968090926⟩,10,3,2,385474,34⟩

theorem cover2775 : Cover (Triangular src2775) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2776 : Request := ⟨⟨⟨556,772,170,4388⟩,5255817068544,9968090926⟩,10,3,2,385474,35⟩

theorem cover2776 : Cover (Triangular src2776) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2777 : Request := ⟨⟨⟨556,772,170,4336⟩,5255817068544,9968090926⟩,10,3,2,385474,36⟩

theorem cover2777 : Cover (Triangular src2777) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2778 : Request := ⟨⟨⟨556,772,170,4286⟩,5255817068544,9968090926⟩,10,3,2,385474,37⟩

theorem cover2778 : Cover (Triangular src2778) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2779 : Request := ⟨⟨⟨556,772,170,4238⟩,5255817068544,9968090926⟩,10,3,2,385474,38⟩

theorem cover2779 : Cover (Triangular src2779) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2780 : Request := ⟨⟨⟨556,772,170,4190⟩,5255817068544,9968090926⟩,10,3,2,385474,39⟩

theorem cover2780 : Cover (Triangular src2780) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2781 : Request := ⟨⟨⟨556,772,170,4145⟩,5255817068544,9968090926⟩,10,3,2,385474,40⟩

theorem cover2781 : Cover (Triangular src2781) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2782 : Request := ⟨⟨⟨556,772,170,4101⟩,5255817068544,9968090926⟩,10,3,2,385474,41⟩

theorem cover2782 : Cover (Triangular src2782) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2783 : Request := ⟨⟨⟨556,772,170,4058⟩,5255817068544,9968090926⟩,10,3,2,385474,42⟩

theorem cover2783 : Cover (Triangular src2783) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2784 : Request := ⟨⟨⟨556,772,170,3715⟩,5255817068544,9968090926⟩,10,3,2,385474,52⟩

theorem cover2784 : Cover (Triangular src2784) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2785 : Request := ⟨⟨⟨560,781,169,12950⟩,5316921262080,10299257375⟩,0,4,1,513967,1⟩

theorem cover2785 : Cover (Triangular src2785) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2786 : Request := ⟨⟨⟨560,781,169,14026⟩,5316921262080,10299257375⟩,1,4,1,513967,1⟩

theorem cover2786 : Cover (Triangular src2786) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2787 : Request := ⟨⟨⟨690,962,208,15626⟩,9921631092736,23645774460⟩,2,4,1,513967,1⟩

theorem cover2787 : Cover (Triangular src2787) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2788 : Request := ⟨⟨⟨560,781,169,16821⟩,5316921262080,10299257375⟩,3,4,1,513967,1⟩

theorem cover2788 : Cover (Triangular src2788) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2789 : Request := ⟨⟨⟨690,962,208,16643⟩,9921631092736,23645774460⟩,3,4,1,513967,1⟩

theorem cover2789 : Cover (Triangular src2789) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2790 : Request := ⟨⟨⟨825,1151,248,20519⟩,16903818182656,48256472894⟩,6,4,1,513967,1⟩

theorem cover2790 : Cover (Triangular src2790) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2791 : Request := ⟨⟨⟨1200,1674,368,26076⟩,52718727069696,218807905514⟩,10,4,1,513967,1⟩

theorem cover2791 : Cover (Triangular src2791) 2579 2433 [2436, 2446, 2473, 2546, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2792 : Request := ⟨⟨⟨1450,2023,445,30498⟩,92998964346880,466511127281⟩,13,4,1,513967,1⟩

theorem cover2792 : Cover (Triangular src2792) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2793 : Request := ⟨⟨⟨2100,2930,632,46195⟩,278060332482560,2019119590628⟩,25,4,1,513967,1⟩

theorem cover2793 : Cover (Triangular src2793) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2794 : Request := ⟨⟨⟨4800,6697,1474,99689⟩,3367547627110400,55891290082931⟩,65,4,1,513967,1⟩

theorem cover2794 : Cover (Triangular src2794) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2795 : Request := ⟨⟨⟨6900,9626,2118,153698⟩,9997036108906496,238415548481346⟩,110,4,1,513967,1⟩

theorem cover2795 : Cover (Triangular src2795) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2796 : Request := ⟨⟨⟨690,963,212,13406⟩,10065769922560,24078187611⟩,0,4,1,513967,2⟩

theorem cover2796 : Cover (Triangular src2796) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2797 : Request := ⟨⟨⟨690,963,208,14303⟩,9921631092736,23724874690⟩,1,4,1,513967,2⟩

theorem cover2797 : Cover (Triangular src2797) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2798 : Request := ⟨⟨⟨690,962,208,16104⟩,9921631092736,23645774460⟩,3,4,1,513967,2⟩

theorem cover2798 : Cover (Triangular src2798) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2799 : Request := ⟨⟨⟨1000,1395,307,22243⟩,30557599170560,105715278267⟩,8,4,1,513967,2⟩

theorem cover2799 : Cover (Triangular src2799) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2800 : Request := ⟨⟨⟨1450,2023,436,29947⟩,91566841790464,459151377566⟩,13,4,1,513967,2⟩

theorem cover2800 : Cover (Triangular src2800) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2801 : Request := ⟨⟨⟨1750,2441,537,37414⟩,163381988556800,988269431527⟩,20,4,1,513967,2⟩

theorem cover2801 : Cover (Triangular src2801) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2802 : Request := ⟨⟨⟨1750,2441,537,52158⟩,163381988556800,988269431527⟩,32,4,1,513967,2⟩

theorem cover2802 : Cover (Triangular src2802) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2803 : Request := ⟨⟨⟨3950,5511,1189,79211⟩,1848744952463360,25241028863276⟩,50,4,1,513967,2⟩

theorem cover2803 : Cover (Triangular src2803) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2804 : Request := ⟨⟨⟨5700,7952,1716,121105⟩,5553838907981824,109384694947514⟩,85,4,1,513967,2⟩

theorem cover2804 : Cover (Triangular src2804) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2805 : Request := ⟨⟨⟨10000,13952,3010,202852⟩,29974681586237440,1035886358306578⟩,145,4,1,513967,2⟩

theorem cover2805 : Cover (Triangular src2805) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2806 : Request := ⟨⟨⟨560,781,169,11700⟩,5316921262080,10299257375⟩,0,4,1,513967,4⟩

theorem cover2806 : Cover (Triangular src2806) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical27. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2807 : Request := ⟨⟨⟨560,781,172,12556⟩,5388141854720,10440670587⟩,1,4,1,513967,4⟩

theorem cover2807 : Cover (Triangular src2807) 2579 2433 [2439, 2459, 2517, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2808 : Request := ⟨⟨⟨690,962,212,14864⟩,10065769922560,23997864317⟩,3,4,1,513967,4⟩

theorem cover2808 : Cover (Triangular src2808) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2809 : Request := ⟨⟨⟨1000,1395,307,22682⟩,30557599170560,105715278267⟩,10,4,1,513967,4⟩

theorem cover2809 : Cover (Triangular src2809) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2810 : Request := ⟨⟨⟨1750,2441,527,35446⟩,161065121873920,973912060302⟩,20,4,1,513967,4⟩

theorem cover2810 : Cover (Triangular src2810) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2811 : Request := ⟨⟨⟨2100,2929,645,47404⟩,282396798484480,2049139102608⟩,32,4,1,513967,4⟩

theorem cover2811 : Cover (Triangular src2811) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2812 : Request := ⟨⟨⟨2100,2929,645,79015⟩,282396798484480,2049139102608⟩,50,4,1,513967,4⟩

theorem cover2812 : Cover (Triangular src2812) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2813 : Request := ⟨⟨⟨4800,6697,1474,89927⟩,3367547627110400,55891290082931⟩,65,4,1,513967,4⟩

theorem cover2813 : Cover (Triangular src2813) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2814 : Request := ⟨⟨⟨3200,4463,982,131523⟩,997767489781760,11028049925768⟩,85,4,1,513967,4⟩

theorem cover2814 : Cover (Triangular src2814) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2815 : Request := ⟨⟨⟨10000,13950,3070,225181⟩,30428373265940480,1051468979452278⟩,190,4,1,513967,4⟩

theorem cover2815 : Cover (Triangular src2815) 2579 2433 [2433, 2436, 2443, 2461, 2508, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2816 : Request := ⟨⟨⟨560,781,172,9560⟩,5388141854720,10440670587⟩,0,4,1,513967,9⟩

theorem cover2816 : Cover (Triangular src2816) 2579 2433 [2439, 2459, 2517, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2817 : Request := ⟨⟨⟨690,963,208,11088⟩,9921631092736,23724874690⟩,1,4,1,513967,9⟩

theorem cover2817 : Cover (Triangular src2817) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2818 : Request := ⟨⟨⟨690,962,208,11702⟩,9921631092736,23645774460⟩,2,4,1,513967,9⟩

theorem cover2818 : Cover (Triangular src2818) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2819 : Request := ⟨⟨⟨690,962,208,13310⟩,9921631092736,23645774460⟩,4,4,1,513967,9⟩

theorem cover2819 : Cover (Triangular src2819) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2820 : Request := ⟨⟨⟨825,1151,248,13851⟩,16903818182656,48256472894⟩,4,4,1,513967,9⟩

theorem cover2820 : Cover (Triangular src2820) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2821 : Request := ⟨⟨⟨1000,1395,301,17468⟩,30103476895744,104105680031⟩,8,4,1,513967,9⟩

theorem cover2821 : Cover (Triangular src2821) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2822 : Request := ⟨⟨⟨1200,1674,368,24285⟩,52718727069696,218807905514⟩,16,4,1,513967,9⟩

theorem cover2822 : Cover (Triangular src2822) 2579 2433 [2436, 2446, 2473, 2546, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2823 : Request := ⟨⟨⟨2100,2930,645,33919⟩,282396798484480,2051392203643⟩,25,4,1,513967,9⟩

theorem cover2823 : Cover (Triangular src2823) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2824 : Request := ⟨⟨⟨3200,4463,982,107914⟩,997767489781760,11028049925768⟩,85,4,1,513967,9⟩

theorem cover2824 : Cover (Triangular src2824) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2825 : Request := ⟨⟨⟨4800,6696,1474,88345⟩,3367547627110400,55864419956306⟩,85,4,1,513967,9⟩

theorem cover2825 : Cover (Triangular src2825) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2826 : Request := ⟨⟨⟨8300,11579,2548,145313⟩,17399709518790656,499124969898998⟩,145,4,1,513967,9⟩

theorem cover2826 : Cover (Triangular src2826) 2579 2433 [2433, 2436, 2444, 2464, 2515, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2827 : Request := ⟨⟨⟨690,963,212,7629⟩,10065769922560,24078187611⟩,0,4,1,513967,16⟩

theorem cover2827 : Cover (Triangular src2827) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2828 : Request := ⟨⟨⟨690,963,208,8232⟩,9921631092736,23724874690⟩,1,4,1,513967,16⟩

theorem cover2828 : Cover (Triangular src2828) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2829 : Request := ⟨⟨⟨825,1151,248,10268⟩,16903818182656,48256472894⟩,4,4,1,513967,16⟩

theorem cover2829 : Cover (Triangular src2829) 2579 2433 [2437, 2451, 2491, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2830 : Request := ⟨⟨⟨1000,1395,307,12530⟩,30557599170560,105715278267⟩,8,4,1,513967,16⟩

theorem cover2830 : Cover (Triangular src2830) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2831 : Request := ⟨⟨⟨1450,2023,445,20342⟩,92998964346880,466511127281⟩,20,4,1,513967,16⟩

theorem cover2831 : Cover (Triangular src2831) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2832 : Request := ⟨⟨⟨2100,2929,645,46136⟩,282396798484480,2049139102608⟩,50,4,1,513967,16⟩

theorem cover2832 : Cover (Triangular src2832) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2833 : Request := ⟨⟨⟨3200,4464,982,41190⟩,997767489781760,11036007960531⟩,50,4,1,513967,16⟩

theorem cover2833 : Cover (Triangular src2833) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2834 : Request := ⟨⟨⟨8300,11579,2548,106382⟩,17399709518790656,499124969898998⟩,145,4,1,513967,16⟩

theorem cover2834 : Cover (Triangular src2834) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2835 : Request := ⟨⟨⟨6900,9623,2118,155860⟩,9997036108906496,238176347849000⟩,190,4,1,513967,16⟩

theorem cover2835 : Cover (Triangular src2835) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2836 : Request := ⟨⟨⟨8300,11575,2548,216345⟩,17399709518790656,498569901356632⟩,245,4,1,513967,16⟩

theorem cover2836 : Cover (Triangular src2836) 2579 2433 [2433, 2436, 2444, 2464, 2515, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2837 : Request := ⟨⟨⟨470,655,144,4174⟩,3184589537280,5168862572⟩,0,4,1,513967,26⟩

theorem cover2837 : Cover (Triangular src2837) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2838 : Request := ⟨⟨⟨560,781,172,4724⟩,5388141854720,10440670587⟩,1,4,1,513967,26⟩

theorem cover2838 : Cover (Triangular src2838) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2839 : Request := ⟨⟨⟨560,781,172,5004⟩,5388141854720,10440670587⟩,2,4,1,513967,26⟩

theorem cover2839 : Cover (Triangular src2839) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2840 : Request := ⟨⟨⟨690,962,212,6539⟩,10065769922560,23997864317⟩,6,4,1,513967,26⟩

theorem cover2840 : Cover (Triangular src2840) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2841 : Request := ⟨⟨⟨1200,1674,361,11271⟩,51955677528064,215563369662⟩,16,4,1,513967,26⟩

theorem cover2841 : Cover (Triangular src2841) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical28. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2842 : Request := ⟨⟨⟨2600,3627,798,24589⟩,535425056505856,4812227595495⟩,50,4,1,513967,26⟩

theorem cover2842 : Cover (Triangular src2842) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2843 : Request := ⟨⟨⟨3200,4463,982,41238⟩,997767489781760,11028049925768⟩,85,4,1,513967,26⟩

theorem cover2843 : Cover (Triangular src2843) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2844 : Request := ⟨⟨⟨8300,11577,2548,81432⟩,17399709518790656,498847383098023⟩,190,4,1,513967,26⟩

theorem cover2844 : Cover (Triangular src2844) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2845 : Request := ⟨⟨⟨10000,13950,3150,83835⟩,31027650042265600,1072717072025530⟩,190,4,1,513967,26⟩

theorem cover2845 : Cover (Triangular src2845) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2846 : Request := ⟨⟨⟨8300,11575,2548,113990⟩,17399709518790656,498569901356632⟩,245,4,1,513967,26⟩

theorem cover2846 : Cover (Triangular src2846) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2847 : Request := ⟨⟨⟨400,558,123,3440⟩,1971918995456,2734096379⟩,0,4,1,513967,30⟩

theorem cover2847 : Cover (Triangular src2847) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2848 : Request := ⟨⟨⟨470,655,144,3835⟩,3184589537280,5168862572⟩,1,4,1,513967,30⟩

theorem cover2848 : Cover (Triangular src2848) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2849 : Request := ⟨⟨⟨560,781,172,4547⟩,5388141854720,10440670587⟩,3,4,1,513967,30⟩

theorem cover2849 : Cover (Triangular src2849) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2850 : Request := ⟨⟨⟨690,962,208,5778⟩,9921631092736,23645774460⟩,6,4,1,513967,30⟩

theorem cover2850 : Cover (Triangular src2850) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2851 : Request := ⟨⟨⟨825,1151,260,6366⟩,17518948515840,50057971890⟩,8,4,1,513967,30⟩

theorem cover2851 : Cover (Triangular src2851) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2852 : Request := ⟨⟨⟨1200,1674,378,9195⟩,53798525730816,223406703910⟩,16,4,1,513967,30⟩

theorem cover2852 : Cover (Triangular src2852) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2853 : Request := ⟨⟨⟨2100,2929,645,17320⟩,282396798484480,2049139102608⟩,40,4,1,513967,30⟩

theorem cover2853 : Cover (Triangular src2853) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2854 : Request := ⟨⟨⟨3950,5509,1213,41896⟩,1877062482395136,25607310424524⟩,110,4,1,513967,30⟩

theorem cover2854 : Cover (Triangular src2854) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2855 : Request := ⟨⟨⟨4800,6695,1474,41093⟩,3367547627110400,55837558620681⟩,110,4,1,513967,30⟩

theorem cover2855 : Cover (Triangular src2855) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2856 : Request := ⟨⟨⟨8300,11577,2548,69068⟩,17399709518790656,498847383098023⟩,190,4,1,513967,30⟩

theorem cover2856 : Cover (Triangular src2856) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2857 : Request := ⟨⟨⟨8300,11575,2548,89518⟩,17399709518790656,498569901356632⟩,245,4,1,513967,30⟩

theorem cover2857 : Cover (Triangular src2857) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2858 : Request := ⟨⟨⟨400,558,123,3034⟩,1971918995456,2734096379⟩,0,4,1,513967,34⟩

theorem cover2858 : Cover (Triangular src2858) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2859 : Request := ⟨⟨⟨470,655,141,3543⟩,3134317133824,5085275599⟩,1,4,1,513967,34⟩

theorem cover2859 : Cover (Triangular src2859) 2579 2433 [2441, 2468, 2550, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2860 : Request := ⟨⟨⟨470,655,144,3606⟩,3184589537280,5168862572⟩,2,4,1,513967,34⟩

theorem cover2860 : Cover (Triangular src2860) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2861 : Request := ⟨⟨⟨470,655,144,3829⟩,3184589537280,5168862572⟩,3,4,1,513967,34⟩

theorem cover2861 : Cover (Triangular src2861) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2862 : Request := ⟨⟨⟨560,781,169,4365⟩,5316921262080,10299257375⟩,4,4,1,513967,34⟩

theorem cover2862 : Cover (Triangular src2862) 2579 2433 [2440, 2463, 2531, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2863 : Request := ⟨⟨⟨690,962,212,5363⟩,10065769922560,23997864317⟩,8,4,1,513967,34⟩

theorem cover2863 : Cover (Triangular src2863) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2864 : Request := ⟨⟨⟨1200,1673,368,10241⟩,52718727069696,218387554859⟩,25,4,1,513967,34⟩

theorem cover2864 : Cover (Triangular src2864) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2865 : Request := ⟨⟨⟨2600,3626,798,21954⟩,535425056505856,4807957255301⟩,65,4,1,513967,34⟩

theorem cover2865 : Cover (Triangular src2865) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2866 : Request := ⟨⟨⟨6900,9623,2174,57324⟩,10196763128627200,243058712908678⟩,190,4,1,513967,34⟩

theorem cover2866 : Cover (Triangular src2866) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2867 : Request := ⟨⟨⟨8300,11575,2615,73091⟩,17745461310914560,508734991702659⟩,245,4,1,513967,34⟩

theorem cover2867 : Cover (Triangular src2867) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2868 : Request := ⟨⟨⟨10000,13948,3070,76599⟩,30428373265940480,1050983571587703⟩,245,4,1,513967,34⟩

theorem cover2868 : Cover (Triangular src2868) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2869 : Request := ⟨⟨⟨325,453,100,2586⟩,1061047500800,1193036697⟩,0,4,1,513967,38⟩

theorem cover2869 : Cover (Triangular src2869) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2870 : Request := ⟨⟨⟨400,558,120,3059⟩,1935519252480,2682384904⟩,1,4,1,513967,38⟩

theorem cover2870 : Cover (Triangular src2870) 2579 2433 [2443, 2477, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2871 : Request := ⟨⟨⟨400,558,123,3132⟩,1971918995456,2734096379⟩,2,4,1,513967,38⟩

theorem cover2871 : Cover (Triangular src2871) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2872 : Request := ⟨⟨⟨470,655,144,3652⟩,3184589537280,5168862572⟩,4,4,1,513967,38⟩

theorem cover2872 : Cover (Triangular src2872) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2873 : Request := ⟨⟨⟨560,781,169,4343⟩,5316921262080,10299257375⟩,6,4,1,513967,38⟩

theorem cover2873 : Cover (Triangular src2873) 2579 2433 [2440, 2463, 2531, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2874 : Request := ⟨⟨⟨690,962,208,5415⟩,9921631092736,23645774460⟩,10,4,1,513967,38⟩

theorem cover2874 : Cover (Triangular src2874) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2875 : Request := ⟨⟨⟨1000,1395,307,7829⟩,30557599170560,105715278267⟩,20,4,1,513967,38⟩

theorem cover2875 : Cover (Triangular src2875) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2876 : Request := ⟨⟨⟨1750,2441,537,13192⟩,163381988556800,988269431527⟩,40,4,1,513967,38⟩

theorem cover2876 : Cover (Triangular src2876) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical29. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2877 : Request := ⟨⟨⟨2600,3626,819,19356⟩,546063062138880,4905972788959⟩,65,4,1,513967,38⟩

theorem cover2877 : Cover (Triangular src2877) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2878 : Request := ⟨⟨⟨4800,6694,1512,39219⟩,3433136573644800,56926029739529⟩,145,4,1,513967,38⟩

theorem cover2878 : Cover (Triangular src2878) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2879 : Request := ⟨⟨⟨8300,11575,2615,64791⟩,17745461310914560,508734991702659⟩,245,4,1,513967,38⟩

theorem cover2879 : Cover (Triangular src2879) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2880 : Request := ⟨⟨⟨325,453,100,2421⟩,1061047500800,1193036697⟩,0,4,1,513967,41⟩

theorem cover2880 : Cover (Triangular src2880) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2881 : Request := ⟨⟨⟨400,558,126,2757⟩,2007957766144,2785382344⟩,1,4,1,513967,41⟩

theorem cover2881 : Cover (Triangular src2881) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2882 : Request := ⟨⟨⟨400,558,126,2912⟩,2007957766144,2785382344⟩,2,4,1,513967,41⟩

theorem cover2882 : Cover (Triangular src2882) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2883 : Request := ⟨⟨⟨400,558,123,3128⟩,1971918995456,2734096379⟩,3,4,1,513967,41⟩

theorem cover2883 : Cover (Triangular src2883) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2884 : Request := ⟨⟨⟨470,655,141,3556⟩,3134317133824,5085275599⟩,4,4,1,513967,41⟩

theorem cover2884 : Cover (Triangular src2884) 2579 2433 [2441, 2468, 2550, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2885 : Request := ⟨⟨⟨560,781,176,4276⟩,5482316038144,10627925923⟩,8,4,1,513967,41⟩

theorem cover2885 : Cover (Triangular src2885) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2886 : Request := ⟨⟨⟨825,1150,253,6273⟩,17161575202816,48873782027⟩,16,4,1,513967,41⟩

theorem cover2886 : Cover (Triangular src2886) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2887 : Request := ⟨⟨⟨3200,4463,1008,22901⟩,1017717693874176,11254299374432⟩,85,4,1,513967,41⟩

theorem cover2887 : Cover (Triangular src2887) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2888 : Request := ⟨⟨⟨4800,6694,1474,37205⟩,3367547627110400,55810706074581⟩,145,4,1,513967,41⟩

theorem cover2888 : Cover (Triangular src2888) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2889 : Request := ⟨⟨⟨5700,7948,1796,46814⟩,5749327563587584,113150499898987⟩,190,4,1,513967,41⟩

theorem cover2889 : Cover (Triangular src2889) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2890 : Request := ⟨⟨⟨8300,11575,2548,61862⟩,17399709518790656,498569901356632⟩,245,4,1,513967,41⟩

theorem cover2890 : Cover (Triangular src2890) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2891 : Request := ⟨⟨⟨325,453,98,2325⟩,1045036793856,1174588250⟩,0,4,1,513967,45⟩

theorem cover2891 : Cover (Triangular src2891) 2579 2433 [2445, 2488, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2892 : Request := ⟨⟨⟨325,453,100,2425⟩,1061047500800,1193036697⟩,1,4,1,513967,45⟩

theorem cover2892 : Cover (Triangular src2892) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2893 : Request := ⟨⟨⟨400,558,123,2758⟩,1971918995456,2734096379⟩,2,4,1,513967,45⟩

theorem cover2893 : Cover (Triangular src2893) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2894 : Request := ⟨⟨⟨400,558,123,2908⟩,1971918995456,2734096379⟩,3,4,1,513967,45⟩

theorem cover2894 : Cover (Triangular src2894) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2895 : Request := ⟨⟨⟨400,558,123,3085⟩,1971918995456,2734096379⟩,4,4,1,513967,45⟩

theorem cover2895 : Cover (Triangular src2895) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2896 : Request := ⟨⟨⟨470,655,144,3534⟩,3184589537280,5168862572⟩,6,4,1,513967,45⟩

theorem cover2896 : Cover (Triangular src2896) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2897 : Request := ⟨⟨⟨690,962,212,5094⟩,10065769922560,23997864317⟩,13,4,1,513967,45⟩

theorem cover2897 : Cover (Triangular src2897) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2898 : Request := ⟨⟨⟨1200,1673,368,9236⟩,52718727069696,218387554859⟩,32,4,1,513967,45⟩

theorem cover2898 : Cover (Triangular src2898) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2899 : Request := ⟨⟨⟨2100,2928,662,16136⟩,288013660979200,2088662039796⟩,65,4,1,513967,45⟩

theorem cover2899 : Cover (Triangular src2899) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2900 : Request := ⟨⟨⟨5700,7948,1796,43077⟩,5749327563587584,113150499898987⟩,190,4,1,513967,45⟩

theorem cover2900 : Cover (Triangular src2900) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2901 : Request := ⟨⟨⟨6900,9621,2174,54702⟩,10196763128627200,242895948111878⟩,245,4,1,513967,45⟩

theorem cover2901 : Cover (Triangular src2901) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2902 : Request := ⟨⟨⟨275,383,83,2090⟩,635228389376,603020643⟩,0,4,1,513967,49⟩

theorem cover2902 : Cover (Triangular src2902) 2579 2433 [2448, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2903 : Request := ⟨⟨⟨325,453,98,2349⟩,1045036793856,1174588250⟩,1,4,1,513967,49⟩

theorem cover2903 : Cover (Triangular src2903) 2579 2433 [2445, 2488, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2904 : Request := ⟨⟨⟨325,453,100,2449⟩,1061047500800,1193036697⟩,2,4,1,513967,49⟩

theorem cover2904 : Cover (Triangular src2904) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2905 : Request := ⟨⟨⟨400,558,123,2900⟩,1971918995456,2734096379⟩,4,4,1,513967,49⟩

theorem cover2905 : Cover (Triangular src2905) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2906 : Request := ⟨⟨⟨470,655,144,3674⟩,3184589537280,5168862572⟩,8,4,1,513967,49⟩

theorem cover2906 : Cover (Triangular src2906) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2907 : Request := ⟨⟨⟨690,962,217,5228⟩,10244384358400,24434817260⟩,16,4,1,513967,49⟩

theorem cover2907 : Cover (Triangular src2907) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2908 : Request := ⟨⟨⟨1450,2022,445,10378⟩,92998964346880,465769321795⟩,40,4,1,513967,49⟩

theorem cover2908 : Cover (Triangular src2908) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2909 : Request := ⟨⟨⟨3200,4462,982,24503⟩,997767489781760,11020095796464⟩,110,4,1,513967,49⟩

theorem cover2909 : Cover (Triangular src2909) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2910 : Request := ⟨⟨⟨3950,5507,1213,31553⟩,1877062482395136,25577387039299⟩,145,4,1,513967,49⟩

theorem cover2910 : Cover (Triangular src2910) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2911 : Request := ⟨⟨⟨5700,7948,1750,41266⟩,5637370734182400,110890906752819⟩,190,4,1,513967,49⟩

theorem cover2911 : Cover (Triangular src2911) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical30. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2912 : Request := ⟨⟨⟨6900,9621,2174,51153⟩,10196763128627200,242895948111878⟩,245,4,1,513967,49⟩

theorem cover2912 : Cover (Triangular src2912) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2913 : Request := ⟨⟨⟨275,383,87,1930⟩,658033868800,625236061⟩,0,4,1,513967,53⟩

theorem cover2913 : Cover (Triangular src2913) 2579 2433 [2448, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2914 : Request := ⟨⟨⟨325,453,98,2243⟩,1045036793856,1174588250⟩,1,4,1,513967,53⟩

theorem cover2914 : Cover (Triangular src2914) 2579 2433 [2446, 2491, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2915 : Request := ⟨⟨⟨325,453,98,2387⟩,1045036793856,1174588250⟩,2,4,1,513967,53⟩

theorem cover2915 : Cover (Triangular src2915) 2579 2433 [2445, 2488, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2916 : Request := ⟨⟨⟨325,453,102,2468⟩,1076928184320,1211360939⟩,3,4,1,513967,53⟩

theorem cover2916 : Cover (Triangular src2916) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2917 : Request := ⟨⟨⟨400,558,123,2767⟩,1971918995456,2734096379⟩,4,4,1,513967,53⟩

theorem cover2917 : Cover (Triangular src2917) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2918 : Request := ⟨⟨⟨400,558,123,3079⟩,1971918995456,2734096379⟩,6,4,1,513967,53⟩

theorem cover2918 : Cover (Triangular src2918) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2919 : Request := ⟨⟨⟨470,655,148,3423⟩,3250957582336,5279398867⟩,8,4,1,513967,53⟩

theorem cover2919 : Cover (Triangular src2919) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2920 : Request := ⟨⟨⟨690,962,212,5025⟩,10065769922560,23997864317⟩,16,4,1,513967,53⟩

theorem cover2920 : Cover (Triangular src2920) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2921 : Request := ⟨⟨⟨1000,1394,307,8064⟩,30557599170560,105471636407⟩,32,4,1,513967,53⟩

theorem cover2921 : Cover (Triangular src2921) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2922 : Request := ⟨⟨⟨1450,2022,457,11316⟩,94890063298560,475487789910⟩,50,4,1,513967,53⟩

theorem cover2922 : Cover (Triangular src2922) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2923 : Request := ⟨⟨⟨4800,6692,1512,37604⟩,3433136573644800,56871238465897⟩,190,4,1,513967,53⟩

theorem cover2923 : Cover (Triangular src2923) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2924 : Request := ⟨⟨⟨556,772,170,6321⟩,5255817068544,9968090926⟩,10,4,2,513966,2⟩

theorem cover2924 : Cover (Triangular src2924) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2925 : Request := ⟨⟨⟨556,772,170,6247⟩,5255817068544,9968090926⟩,10,4,2,513966,3⟩

theorem cover2925 : Cover (Triangular src2925) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2926 : Request := ⟨⟨⟨556,772,170,6099⟩,5255817068544,9968090926⟩,10,4,2,513966,5⟩

theorem cover2926 : Cover (Triangular src2926) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2927 : Request := ⟨⟨⟨556,772,170,6027⟩,5255817068544,9968090926⟩,10,4,2,513966,6⟩

theorem cover2927 : Cover (Triangular src2927) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2928 : Request := ⟨⟨⟨556,772,170,5954⟩,5255817068544,9968090926⟩,10,4,2,513966,7⟩

theorem cover2928 : Cover (Triangular src2928) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2929 : Request := ⟨⟨⟨556,772,170,5883⟩,5255817068544,9968090926⟩,10,4,2,513966,8⟩

theorem cover2929 : Cover (Triangular src2929) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2930 : Request := ⟨⟨⟨556,772,170,5812⟩,5255817068544,9968090926⟩,10,4,2,513966,9⟩

theorem cover2930 : Cover (Triangular src2930) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2931 : Request := ⟨⟨⟨556,772,170,5741⟩,5255817068544,9968090926⟩,10,4,2,513966,10⟩

theorem cover2931 : Cover (Triangular src2931) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2932 : Request := ⟨⟨⟨556,772,170,5672⟩,5255817068544,9968090926⟩,10,4,2,513966,11⟩

theorem cover2932 : Cover (Triangular src2932) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2933 : Request := ⟨⟨⟨556,772,170,5603⟩,5255817068544,9968090926⟩,10,4,2,513966,12⟩

theorem cover2933 : Cover (Triangular src2933) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2934 : Request := ⟨⟨⟨556,772,170,5534⟩,5255817068544,9968090926⟩,10,4,2,513966,13⟩

theorem cover2934 : Cover (Triangular src2934) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2935 : Request := ⟨⟨⟨556,772,170,5467⟩,5255817068544,9968090926⟩,10,4,2,513966,14⟩

theorem cover2935 : Cover (Triangular src2935) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2936 : Request := ⟨⟨⟨556,772,170,5400⟩,5255817068544,9968090926⟩,10,4,2,513966,15⟩

theorem cover2936 : Cover (Triangular src2936) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2937 : Request := ⟨⟨⟨556,772,170,5334⟩,5255817068544,9968090926⟩,10,4,2,513966,16⟩

theorem cover2937 : Cover (Triangular src2937) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2938 : Request := ⟨⟨⟨556,772,170,5269⟩,5255817068544,9968090926⟩,10,4,2,513966,17⟩

theorem cover2938 : Cover (Triangular src2938) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2939 : Request := ⟨⟨⟨556,772,170,5205⟩,5255817068544,9968090926⟩,10,4,2,513966,18⟩

theorem cover2939 : Cover (Triangular src2939) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2940 : Request := ⟨⟨⟨556,772,170,5141⟩,5255817068544,9968090926⟩,10,4,2,513966,19⟩

theorem cover2940 : Cover (Triangular src2940) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2941 : Request := ⟨⟨⟨556,772,170,5079⟩,5255817068544,9968090926⟩,10,4,2,513966,20⟩

theorem cover2941 : Cover (Triangular src2941) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2942 : Request := ⟨⟨⟨556,772,170,5017⟩,5255817068544,9968090926⟩,10,4,2,513966,21⟩

theorem cover2942 : Cover (Triangular src2942) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2943 : Request := ⟨⟨⟨556,772,170,4956⟩,5255817068544,9968090926⟩,10,4,2,513966,22⟩

theorem cover2943 : Cover (Triangular src2943) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2944 : Request := ⟨⟨⟨556,772,170,4897⟩,5255817068544,9968090926⟩,10,4,2,513966,23⟩

theorem cover2944 : Cover (Triangular src2944) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2945 : Request := ⟨⟨⟨556,772,170,4838⟩,5255817068544,9968090926⟩,10,4,2,513966,24⟩

theorem cover2945 : Cover (Triangular src2945) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2946 : Request := ⟨⟨⟨556,772,170,4780⟩,5255817068544,9968090926⟩,10,4,2,513966,25⟩

theorem cover2946 : Cover (Triangular src2946) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical31. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2947 : Request := ⟨⟨⟨556,772,170,4724⟩,5255817068544,9968090926⟩,10,4,2,513966,26⟩

theorem cover2947 : Cover (Triangular src2947) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2948 : Request := ⟨⟨⟨556,772,170,4668⟩,5255817068544,9968090926⟩,10,4,2,513966,27⟩

theorem cover2948 : Cover (Triangular src2948) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2949 : Request := ⟨⟨⟨556,772,170,4614⟩,5255817068544,9968090926⟩,10,4,2,513966,28⟩

theorem cover2949 : Cover (Triangular src2949) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2950 : Request := ⟨⟨⟨556,772,170,4560⟩,5255817068544,9968090926⟩,10,4,2,513966,29⟩

theorem cover2950 : Cover (Triangular src2950) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2951 : Request := ⟨⟨⟨556,772,170,4508⟩,5255817068544,9968090926⟩,10,4,2,513966,30⟩

theorem cover2951 : Cover (Triangular src2951) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2952 : Request := ⟨⟨⟨556,772,170,4457⟩,5255817068544,9968090926⟩,10,4,2,513966,31⟩

theorem cover2952 : Cover (Triangular src2952) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2953 : Request := ⟨⟨⟨556,772,170,4407⟩,5255817068544,9968090926⟩,10,4,2,513966,32⟩

theorem cover2953 : Cover (Triangular src2953) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2954 : Request := ⟨⟨⟨556,772,170,4358⟩,5255817068544,9968090926⟩,10,4,2,513966,33⟩

theorem cover2954 : Cover (Triangular src2954) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2955 : Request := ⟨⟨⟨556,772,170,4311⟩,5255817068544,9968090926⟩,10,4,2,513966,34⟩

theorem cover2955 : Cover (Triangular src2955) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2956 : Request := ⟨⟨⟨556,772,170,4265⟩,5255817068544,9968090926⟩,10,4,2,513966,35⟩

theorem cover2956 : Cover (Triangular src2956) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2957 : Request := ⟨⟨⟨556,772,170,4220⟩,5255817068544,9968090926⟩,10,4,2,513966,36⟩

theorem cover2957 : Cover (Triangular src2957) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2958 : Request := ⟨⟨⟨556,772,170,4176⟩,5255817068544,9968090926⟩,10,4,2,513966,37⟩

theorem cover2958 : Cover (Triangular src2958) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2959 : Request := ⟨⟨⟨556,772,170,4133⟩,5255817068544,9968090926⟩,10,4,2,513966,38⟩

theorem cover2959 : Cover (Triangular src2959) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2960 : Request := ⟨⟨⟨556,772,170,4092⟩,5255817068544,9968090926⟩,10,4,2,513966,39⟩

theorem cover2960 : Cover (Triangular src2960) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2961 : Request := ⟨⟨⟨556,772,170,4052⟩,5255817068544,9968090926⟩,10,4,2,513966,40⟩

theorem cover2961 : Cover (Triangular src2961) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2962 : Request := ⟨⟨⟨556,772,170,4013⟩,5255817068544,9968090926⟩,10,4,2,513966,41⟩

theorem cover2962 : Cover (Triangular src2962) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2963 : Request := ⟨⟨⟨556,772,170,3976⟩,5255817068544,9968090926⟩,10,4,2,513966,42⟩

theorem cover2963 : Cover (Triangular src2963) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2964 : Request := ⟨⟨⟨400,558,123,7489⟩,1971918995456,2734096379⟩,0,5,1,642459,1⟩

theorem cover2964 : Cover (Triangular src2964) 2579 2433 [2442, 2473, 2568, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2965 : Request := ⟨⟨⟨470,655,141,8551⟩,3134317133824,5085275599⟩,1,5,1,642459,1⟩

theorem cover2965 : Cover (Triangular src2965) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2966 : Request := ⟨⟨⟨470,655,141,9210⟩,3134317133824,5085275599⟩,2,5,1,642459,1⟩

theorem cover2966 : Cover (Triangular src2966) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2967 : Request := ⟨⟨⟨560,781,169,10669⟩,5316921262080,10299257375⟩,4,5,1,642459,1⟩

theorem cover2967 : Cover (Triangular src2967) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2968 : Request := ⟨⟨⟨690,962,212,13347⟩,10065769922560,23997864317⟩,8,5,1,642459,1⟩

theorem cover2968 : Cover (Triangular src2968) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2969 : Request := ⟨⟨⟨1000,1395,301,17883⟩,30103476895744,104105680031⟩,13,5,1,642459,1⟩

theorem cover2969 : Cover (Triangular src2969) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2970 : Request := ⟨⟨⟨1450,2022,445,26175⟩,92998964346880,465769321795⟩,25,5,1,642459,1⟩

theorem cover2970 : Cover (Triangular src2970) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2971 : Request := ⟨⟨⟨1450,2022,436,32318⟩,91566841790464,458421718666⟩,32,5,1,642459,1⟩

theorem cover2971 : Cover (Triangular src2971) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2972 : Request := ⟨⟨⟨2100,2929,645,37466⟩,282396798484480,2049139102608⟩,40,5,1,642459,1⟩

theorem cover2972 : Cover (Triangular src2972) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2973 : Request := ⟨⟨⟨8300,11577,2498,153796⟩,17139238515245056,491197457313663⟩,190,5,1,642459,1⟩

theorem cover2973 : Cover (Triangular src2973) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2974 : Request := ⟨⟨⟨400,558,120,7522⟩,1935519252480,2682384904⟩,0,5,1,642459,2⟩

theorem cover2974 : Cover (Triangular src2974) 2579 2433 [2442, 2473, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2975 : Request := ⟨⟨⟨400,558,123,7986⟩,1971918995456,2734096379⟩,1,5,1,642459,2⟩

theorem cover2975 : Cover (Triangular src2975) 2579 2433 [2442, 2473, 2568, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2976 : Request := ⟨⟨⟨560,781,169,9239⟩,5316921262080,10299257375⟩,2,5,1,642459,2⟩

theorem cover2976 : Cover (Triangular src2976) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2977 : Request := ⟨⟨⟨560,781,169,9785⟩,5316921262080,10299257375⟩,3,5,1,642459,2⟩

theorem cover2977 : Cover (Triangular src2977) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2978 : Request := ⟨⟨⟨560,781,169,10399⟩,5316921262080,10299257375⟩,4,5,1,642459,2⟩

theorem cover2978 : Cover (Triangular src2978) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2979 : Request := ⟨⟨⟨690,962,208,13330⟩,9921631092736,23645774460⟩,8,5,1,642459,2⟩

theorem cover2979 : Cover (Triangular src2979) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2980 : Request := ⟨⟨⟨1000,1395,307,15486⟩,30557599170560,105715278267⟩,10,5,1,642459,2⟩

theorem cover2980 : Cover (Triangular src2980) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2981 : Request := ⟨⟨⟨1450,2022,445,25505⟩,92998964346880,465769321795⟩,25,5,1,642459,2⟩

theorem cover2981 : Cover (Triangular src2981) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

end Merged_CP_Batch_MidJoinStockPhysical24_fef36ac341316ebb

-- merge9 module CP_Batch_MidJoinStockPhysical32_a582b04017a8037b
section Merged_CP_Batch_MidJoinStockPhysical32_a582b04017a8037b

/- Transported from Checkpoint.MidJoinStockPhysical32. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src2982 : Request := ⟨⟨⟨2100,2929,645,36507⟩,282396798484480,2049139102608⟩,40,5,1,642459,2⟩

theorem cover2982 : Cover (Triangular src2982) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2983 : Request := ⟨⟨⟨2100,2928,645,60108⟩,282396798484480,2046887686018⟩,65,5,1,642459,2⟩

theorem cover2983 : Cover (Triangular src2983) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2984 : Request := ⟨⟨⟨5700,7951,1750,90765⟩,5637370734182400,111025751789870⟩,110,5,1,642459,2⟩

theorem cover2984 : Cover (Triangular src2984) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2985 : Request := ⟨⟨⟨470,655,144,7181⟩,3184589537280,5168862572⟩,0,5,1,642459,4⟩

theorem cover2985 : Cover (Triangular src2985) 2579 2433 [2440, 2464, 2536, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2986 : Request := ⟨⟨⟨470,655,144,7680⟩,3184589537280,5168862572⟩,1,5,1,642459,4⟩

theorem cover2986 : Cover (Triangular src2986) 2579 2433 [2440, 2464, 2536, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2987 : Request := ⟨⟨⟨470,655,144,8255⟩,3184589537280,5168862572⟩,2,5,1,642459,4⟩

theorem cover2987 : Cover (Triangular src2987) 2579 2433 [2440, 2464, 2536, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2988 : Request := ⟨⟨⟨470,655,144,8923⟩,3184589537280,5168862572⟩,3,5,1,642459,4⟩

theorem cover2988 : Cover (Triangular src2988) 2579 2433 [2440, 2464, 2536, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2989 : Request := ⟨⟨⟨470,655,144,9708⟩,3184589537280,5168862572⟩,4,5,1,642459,4⟩

theorem cover2989 : Cover (Triangular src2989) 2579 2433 [2440, 2464, 2536, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2990 : Request := ⟨⟨⟨690,962,212,12325⟩,10065769922560,23997864317⟩,8,5,1,642459,4⟩

theorem cover2990 : Cover (Triangular src2990) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2991 : Request := ⟨⟨⟨1200,1674,368,18530⟩,52718727069696,218807905514⟩,16,5,1,642459,4⟩

theorem cover2991 : Cover (Triangular src2991) 2579 2433 [2436, 2446, 2473, 2546, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2992 : Request := ⟨⟨⟨1750,2441,537,29066⟩,163381988556800,988269431527⟩,32,5,1,642459,4⟩

theorem cover2992 : Cover (Triangular src2992) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2993 : Request := ⟨⟨⟨3950,5510,1189,67606⟩,1848744952463360,25226292539926⟩,85,5,1,642459,4⟩

theorem cover2993 : Cover (Triangular src2993) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2994 : Request := ⟨⟨⟨3200,4462,982,96179⟩,997767489781760,11020095796464⟩,110,5,1,642459,4⟩

theorem cover2994 : Cover (Triangular src2994) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2995 : Request := ⟨⟨⟨8300,11577,2548,137972⟩,17399709518790656,498847383098023⟩,190,5,1,642459,4⟩

theorem cover2995 : Cover (Triangular src2995) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2996 : Request := ⟨⟨⟨400,558,123,5994⟩,1971918995456,2734096379⟩,0,5,1,642459,9⟩

theorem cover2996 : Cover (Triangular src2996) 2579 2433 [2442, 2473, 2568, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2997 : Request := ⟨⟨⟨470,655,141,6874⟩,3134317133824,5085275599⟩,1,5,1,642459,9⟩

theorem cover2997 : Cover (Triangular src2997) 2579 2433 [2441, 2468, 2550, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2998 : Request := ⟨⟨⟨470,655,141,8011⟩,3134317133824,5085275599⟩,3,5,1,642459,9⟩

theorem cover2998 : Cover (Triangular src2998) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src2999 : Request := ⟨⟨⟨690,962,212,10681⟩,10065769922560,23997864317⟩,8,5,1,642459,9⟩

theorem cover2999 : Cover (Triangular src2999) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3000 : Request := ⟨⟨⟨1200,1673,368,20843⟩,52718727069696,218387554859⟩,25,5,1,642459,9⟩

theorem cover3000 : Cover (Triangular src3000) 2579 2433 [2436, 2446, 2473, 2547, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3001 : Request := ⟨⟨⟨2100,2929,645,30028⟩,282396798484480,2049139102608⟩,40,5,1,642459,9⟩

theorem cover3001 : Cover (Triangular src3001) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3002 : Request := ⟨⟨⟨2600,3625,798,63834⟩,535425056505856,4803689494279⟩,85,5,1,642459,9⟩

theorem cover3002 : Cover (Triangular src3002) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3003 : Request := ⟨⟨⟨4800,6692,1474,165879⟩,3367547627110400,55757027345056⟩,190,5,1,642459,9⟩

theorem cover3003 : Cover (Triangular src3003) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3004 : Request := ⟨⟨⟨10000,13948,3070,151223⟩,30428373265940480,1050983571587703⟩,245,5,1,642459,9⟩

theorem cover3004 : Cover (Triangular src3004) 2579 2433 [2433, 2436, 2444, 2464, 2515, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3005 : Request := ⟨⟨⟨400,558,123,4812⟩,1971918995456,2734096379⟩,0,5,1,642459,16⟩

theorem cover3005 : Cover (Triangular src3005) 2579 2433 [2442, 2473, 2568, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3006 : Request := ⟨⟨⟨470,655,141,5549⟩,3134317133824,5085275599⟩,1,5,1,642459,16⟩

theorem cover3006 : Cover (Triangular src3006) 2579 2433 [2441, 2468, 2550, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3007 : Request := ⟨⟨⟨470,655,141,5956⟩,3134317133824,5085275599⟩,2,5,1,642459,16⟩

theorem cover3007 : Cover (Triangular src3007) 2579 2433 [2441, 2468, 2550, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3008 : Request := ⟨⟨⟨560,781,169,6902⟩,5316921262080,10299257375⟩,4,5,1,642459,16⟩

theorem cover3008 : Cover (Triangular src3008) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3009 : Request := ⟨⟨⟨690,962,212,8565⟩,10065769922560,23997864317⟩,8,5,1,642459,16⟩

theorem cover3009 : Cover (Triangular src3009) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3010 : Request := ⟨⟨⟨1000,1395,307,12404⟩,30557599170560,105715278267⟩,16,5,1,642459,16⟩

theorem cover3010 : Cover (Triangular src3010) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3011 : Request := ⟨⟨⟨1750,2441,537,23768⟩,163381988556800,988269431527⟩,40,5,1,642459,16⟩

theorem cover3011 : Cover (Triangular src3011) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3012 : Request := ⟨⟨⟨2600,3625,798,50533⟩,535425056505856,4803689494279⟩,85,5,1,642459,16⟩

theorem cover3012 : Cover (Triangular src3012) 2579 2433 [2434, 2439, 2452, 2486, 2576, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3013 : Request := ⟨⟨⟨5700,7950,1750,73417⟩,5637370734182400,110980791054694⟩,145,5,1,642459,16⟩

theorem cover3013 : Cover (Triangular src3013) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3014 : Request := ⟨⟨⟨4800,6692,1474,130391⟩,3367547627110400,55757027345056⟩,190,5,1,642459,16⟩

theorem cover3014 : Cover (Triangular src3014) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3015 : Request := ⟨⟨⟨10000,13948,3070,121502⟩,30428373265940480,1050983571587703⟩,245,5,1,642459,16⟩

theorem cover3015 : Cover (Triangular src3015) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3016 : Request := ⟨⟨⟨325,453,100,3389⟩,1061047500800,1193036697⟩,0,5,1,642459,26⟩

theorem cover3016 : Cover (Triangular src3016) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical33. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src3017 : Request := ⟨⟨⟨400,558,123,3762⟩,1971918995456,2734096379⟩,1,5,1,642459,26⟩

theorem cover3017 : Cover (Triangular src3017) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3018 : Request := ⟨⟨⟨470,655,141,4617⟩,3134317133824,5085275599⟩,3,5,1,642459,26⟩

theorem cover3018 : Cover (Triangular src3018) 2579 2433 [2441, 2468, 2550, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3019 : Request := ⟨⟨⟨560,781,172,5438⟩,5388141854720,10440670587⟩,6,5,1,642459,26⟩

theorem cover3019 : Cover (Triangular src3019) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3020 : Request := ⟨⟨⟨825,1151,253,7861⟩,17161575202816,49010625289⟩,13,5,1,642459,26⟩

theorem cover3020 : Cover (Triangular src3020) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3021 : Request := ⟨⟨⟨1450,2022,445,14231⟩,92998964346880,465769321795⟩,32,5,1,642459,26⟩

theorem cover3021 : Cover (Triangular src3021) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3022 : Request := ⟨⟨⟨3200,4463,982,32168⟩,997767489781760,11028049925768⟩,85,5,1,642459,26⟩

theorem cover3022 : Cover (Triangular src3022) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3023 : Request := ⟨⟨⟨3200,4462,982,44420⟩,997767489781760,11020095796464⟩,110,5,1,642459,26⟩

theorem cover3023 : Cover (Triangular src3023) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3024 : Request := ⟨⟨⟨3950,5507,1244,59170⟩,1913299978158080,26084011577468⟩,145,5,1,642459,26⟩

theorem cover3024 : Cover (Triangular src3024) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3025 : Request := ⟨⟨⟨4800,6692,1474,85405⟩,3367547627110400,55757027345056⟩,190,5,1,642459,26⟩

theorem cover3025 : Cover (Triangular src3025) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3026 : Request := ⟨⟨⟨6900,9623,2174,66602⟩,10196763128627200,243058712908678⟩,190,5,1,642459,26⟩

theorem cover3026 : Cover (Triangular src3026) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3027 : Request := ⟨⟨⟨275,383,84,2264⟩,640970915840,608607683⟩,0,5,1,642459,41⟩

theorem cover3027 : Cover (Triangular src3027) 2579 2433 [2448, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3028 : Request := ⟨⟨⟨325,453,100,2500⟩,1061047500800,1193036697⟩,1,5,1,642459,41⟩

theorem cover3028 : Cover (Triangular src3028) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3029 : Request := ⟨⟨⟨400,558,123,2996⟩,1971918995456,2734096379⟩,3,5,1,642459,41⟩

theorem cover3029 : Cover (Triangular src3029) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3030 : Request := ⟨⟨⟨470,655,144,3643⟩,3184589537280,5168862572⟩,6,5,1,642459,41⟩

theorem cover3030 : Cover (Triangular src3030) 2579 2433 [2441, 2468, 2549, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3031 : Request := ⟨⟨⟨560,781,172,4531⟩,5388141854720,10440670587⟩,10,5,1,642459,41⟩

theorem cover3031 : Cover (Triangular src3031) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3032 : Request := ⟨⟨⟨1200,1673,368,9521⟩,52718727069696,218387554859⟩,32,5,1,642459,41⟩

theorem cover3032 : Cover (Triangular src3032) 2579 2433 [2436, 2447, 2477, 2558, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3033 : Request := ⟨⟨⟨2100,2928,645,16935⟩,282396798484480,2046887686018⟩,65,5,1,642459,41⟩

theorem cover3033 : Cover (Triangular src3033) 2579 2433 [2435, 2443, 2464, 2519, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3034 : Request := ⟨⟨⟨3950,5507,1244,34502⟩,1913299978158080,26084011577468⟩,145,5,1,642459,41⟩

theorem cover3034 : Cover (Triangular src3034) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3035 : Request := ⟨⟨⟨5700,7948,1750,45252⟩,5637370734182400,110890906752819⟩,190,5,1,642459,41⟩

theorem cover3035 : Cover (Triangular src3035) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3036 : Request := ⟨⟨⟨5620,7835,1720,60361⟩,5390441861611520,104477286568219⟩,237,5,1,642459,41⟩

theorem cover3036 : Cover (Triangular src3036) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3037 : Request := ⟨⟨⟨556,772,170,5931⟩,5255817068544,9968090926⟩,10,5,2,642458,2⟩

theorem cover3037 : Cover (Triangular src3037) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3038 : Request := ⟨⟨⟨556,772,170,5867⟩,5255817068544,9968090926⟩,10,5,2,642458,3⟩

theorem cover3038 : Cover (Triangular src3038) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3039 : Request := ⟨⟨⟨556,772,170,5740⟩,5255817068544,9968090926⟩,10,5,2,642458,5⟩

theorem cover3039 : Cover (Triangular src3039) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3040 : Request := ⟨⟨⟨556,772,170,5431⟩,5255817068544,9968090926⟩,10,5,2,642458,10⟩

theorem cover3040 : Cover (Triangular src3040) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3041 : Request := ⟨⟨⟨556,772,170,5023⟩,5255817068544,9968090926⟩,10,5,2,642458,17⟩

theorem cover3041 : Cover (Triangular src3041) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3042 : Request := ⟨⟨⟨556,772,170,4504⟩,5255817068544,9968090926⟩,10,5,2,642458,27⟩

theorem cover3042 : Cover (Triangular src3042) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3043 : Request := ⟨⟨⟨556,772,170,4321⟩,5255817068544,9968090926⟩,10,5,2,642458,31⟩

theorem cover3043 : Cover (Triangular src3043) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3044 : Request := ⟨⟨⟨556,772,170,4154⟩,5255817068544,9968090926⟩,10,5,2,642458,35⟩

theorem cover3044 : Cover (Triangular src3044) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3045 : Request := ⟨⟨⟨556,772,170,4003⟩,5255817068544,9968090926⟩,10,5,2,642458,39⟩

theorem cover3045 : Cover (Triangular src3045) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3046 : Request := ⟨⟨⟨556,772,170,3901⟩,5255817068544,9968090926⟩,10,5,2,642458,42⟩

theorem cover3046 : Cover (Triangular src3046) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3047 : Request := ⟨⟨⟨556,772,170,3780⟩,5255817068544,9968090926⟩,10,5,2,642458,46⟩

theorem cover3047 : Cover (Triangular src3047) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3048 : Request := ⟨⟨⟨556,772,170,3675⟩,5255817068544,9968090926⟩,10,5,2,642458,50⟩

theorem cover3048 : Cover (Triangular src3048) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3049 : Request := ⟨⟨⟨556,772,170,3585⟩,5255817068544,9968090926⟩,10,5,2,642458,54⟩

theorem cover3049 : Cover (Triangular src3049) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3050 : Request := ⟨⟨⟨325,453,100,5097⟩,1061047500800,1193036697⟩,0,6,1,770951,1⟩

theorem cover3050 : Cover (Triangular src3050) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3051 : Request := ⟨⟨⟨325,453,100,5593⟩,1061047500800,1193036697⟩,1,6,1,770951,1⟩

theorem cover3051 : Cover (Triangular src3051) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical34. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src3052 : Request := ⟨⟨⟨400,558,120,6366⟩,1935519252480,2682384904⟩,2,6,1,770951,1⟩

theorem cover3052 : Cover (Triangular src3052) 2579 2433 [2442, 2473, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3053 : Request := ⟨⟨⟨470,655,141,7411⟩,3134317133824,5085275599⟩,4,6,1,770951,1⟩

theorem cover3053 : Cover (Triangular src3053) 2579 2433 [2441, 2468, 2550, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3054 : Request := ⟨⟨⟨560,781,172,9150⟩,5388141854720,10440670587⟩,8,6,1,770951,1⟩

theorem cover3054 : Cover (Triangular src3054) 2579 2433 [2439, 2459, 2517, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3055 : Request := ⟨⟨⟨690,962,212,11665⟩,10065769922560,23997864317⟩,13,6,1,770951,1⟩

theorem cover3055 : Cover (Triangular src3055) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3056 : Request := ⟨⟨⟨1000,1395,307,15341⟩,30557599170560,105715278267⟩,20,6,1,770951,1⟩

theorem cover3056 : Cover (Triangular src3056) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3057 : Request := ⟨⟨⟨1200,1673,368,17962⟩,52718727069696,218387554859⟩,25,6,1,770951,1⟩

theorem cover3057 : Cover (Triangular src3057) 2579 2433 [2436, 2446, 2473, 2547, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3058 : Request := ⟨⟨⟨1750,2441,537,25782⟩,163381988556800,988269431527⟩,40,6,1,770951,1⟩

theorem cover3058 : Cover (Triangular src3058) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3059 : Request := ⟨⟨⟨4800,6694,1474,78453⟩,3367547627110400,55810706074581⟩,145,6,1,770951,1⟩

theorem cover3059 : Cover (Triangular src3059) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3060 : Request := ⟨⟨⟨8300,11575,2548,129545⟩,17399709518790656,498569901356632⟩,245,6,1,770951,1⟩

theorem cover3060 : Cover (Triangular src3060) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3061 : Request := ⟨⟨⟨325,453,98,5118⟩,1045036793856,1174588250⟩,0,6,1,770951,2⟩

theorem cover3061 : Cover (Triangular src3061) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3062 : Request := ⟨⟨⟨325,453,100,5483⟩,1061047500800,1193036697⟩,1,6,1,770951,2⟩

theorem cover3062 : Cover (Triangular src3062) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3063 : Request := ⟨⟨⟨400,558,123,6487⟩,1971918995456,2734096379⟩,3,6,1,770951,2⟩

theorem cover3063 : Cover (Triangular src3063) 2579 2433 [2442, 2473, 2568, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3064 : Request := ⟨⟨⟨470,655,144,7989⟩,3184589537280,5168862572⟩,6,6,1,770951,2⟩

theorem cover3064 : Cover (Triangular src3064) 2579 2433 [2440, 2464, 2536, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3065 : Request := ⟨⟨⟨560,781,176,9999⟩,5482316038144,10627925923⟩,10,6,1,770951,2⟩

theorem cover3065 : Cover (Triangular src3065) 2579 2433 [2439, 2459, 2517, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3066 : Request := ⟨⟨⟨825,1150,248,13386⟩,16903818182656,48121815022⟩,16,6,1,770951,2⟩

theorem cover3066 : Cover (Triangular src3066) 2579 2433 [2437, 2451, 2491, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3067 : Request := ⟨⟨⟨1200,1673,368,17611⟩,52718727069696,218387554859⟩,25,6,1,770951,2⟩

theorem cover3067 : Cover (Triangular src3067) 2579 2433 [2436, 2446, 2473, 2547, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3068 : Request := ⟨⟨⟨1200,1673,368,41393⟩,52718727069696,218387554859⟩,50,6,1,770951,2⟩

theorem cover3068 : Cover (Triangular src3068) 2579 2433 [2435, 2444, 2468, 2533, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3069 : Request := ⟨⟨⟨2100,2928,645,37514⟩,282396798484480,2046887686018⟩,65,6,1,770951,2⟩

theorem cover3069 : Cover (Triangular src3069) 2579 2433 [2434, 2440, 2455, 2495, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3070 : Request := ⟨⟨⟨4800,6694,1445,79638⟩,3317023033262080,54952917346103⟩,145,6,1,770951,2⟩

theorem cover3070 : Cover (Triangular src3070) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3071 : Request := ⟨⟨⟨8300,11575,2548,127011⟩,17399709518790656,498569901356632⟩,245,6,1,770951,2⟩

theorem cover3071 : Cover (Triangular src3071) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3072 : Request := ⟨⟨⟨325,453,98,4917⟩,1045036793856,1174588250⟩,0,6,1,770951,4⟩

theorem cover3072 : Cover (Triangular src3072) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3073 : Request := ⟨⟨⟨325,453,98,5407⟩,1045036793856,1174588250⟩,1,6,1,770951,4⟩

theorem cover3073 : Cover (Triangular src3073) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3074 : Request := ⟨⟨⟨325,453,100,5832⟩,1061047500800,1193036697⟩,2,6,1,770951,4⟩

theorem cover3074 : Cover (Triangular src3074) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3075 : Request := ⟨⟨⟨400,558,123,6741⟩,1971918995456,2734096379⟩,4,6,1,770951,4⟩

theorem cover3075 : Cover (Triangular src3075) 2579 2433 [2442, 2473, 2568, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3076 : Request := ⟨⟨⟨470,655,144,7672⟩,3184589537280,5168862572⟩,6,6,1,770951,4⟩

theorem cover3076 : Cover (Triangular src3076) 2579 2433 [2440, 2464, 2536, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3077 : Request := ⟨⟨⟨690,962,212,9675⟩,10065769922560,23997864317⟩,10,6,1,770951,4⟩

theorem cover3077 : Cover (Triangular src3077) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3078 : Request := ⟨⟨⟨1000,1395,307,12984⟩,30557599170560,105715278267⟩,16,6,1,770951,4⟩

theorem cover3078 : Cover (Triangular src3078) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3079 : Request := ⟨⟨⟨1450,2022,445,23937⟩,92998964346880,465769321795⟩,40,6,1,770951,4⟩

theorem cover3079 : Cover (Triangular src3079) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3080 : Request := ⟨⟨⟨1450,2021,445,53870⟩,92998964346880,465028319332⟩,65,6,1,770951,4⟩

theorem cover3080 : Cover (Triangular src3080) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3081 : Request := ⟨⟨⟨3200,4463,982,45731⟩,997767489781760,11028049925768⟩,85,6,1,770951,4⟩

theorem cover3081 : Cover (Triangular src3081) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3082 : Request := ⟨⟨⟨5700,7950,1750,76096⟩,5637370734182400,110980791054694⟩,145,6,1,770951,4⟩

theorem cover3082 : Cover (Triangular src3082) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3083 : Request := ⟨⟨⟨325,453,98,4429⟩,1045036793856,1174588250⟩,0,6,1,770951,9⟩

theorem cover3083 : Cover (Triangular src3083) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3084 : Request := ⟨⟨⟨325,453,98,4867⟩,1045036793856,1174588250⟩,1,6,1,770951,9⟩

theorem cover3084 : Cover (Triangular src3084) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3085 : Request := ⟨⟨⟨400,558,123,5606⟩,1971918995456,2734096379⟩,3,6,1,770951,9⟩

theorem cover3085 : Cover (Triangular src3085) 2579 2433 [2442, 2473, 2568, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3086 : Request := ⟨⟨⟨470,655,144,6901⟩,3184589537280,5168862572⟩,6,6,1,770951,9⟩

theorem cover3086 : Cover (Triangular src3086) 2579 2433 [2440, 2464, 2536, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical35. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src3087 : Request := ⟨⟨⟨560,781,172,8679⟩,5388141854720,10440670587⟩,10,6,1,770951,9⟩

theorem cover3087 : Cover (Triangular src3087) 2579 2433 [2439, 2459, 2517, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3088 : Request := ⟨⟨⟨1000,1395,301,13432⟩,30103476895744,104105680031⟩,20,6,1,770951,9⟩

theorem cover3088 : Cover (Triangular src3088) 2579 2433 [2436, 2447, 2478, 2563, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3089 : Request := ⟨⟨⟨1450,2022,457,21321⟩,94890063298560,475487789910⟩,40,6,1,770951,9⟩

theorem cover3089 : Cover (Triangular src3089) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3090 : Request := ⟨⟨⟨1200,1673,378,35081⟩,53798525730816,222977190790⟩,50,6,1,770951,9⟩

theorem cover3090 : Cover (Triangular src3090) 2579 2433 [2436, 2446, 2473, 2546, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3091 : Request := ⟨⟨⟨3200,4463,982,41180⟩,997767489781760,11028049925768⟩,85,6,1,770951,9⟩

theorem cover3091 : Cover (Triangular src3091) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3092 : Request := ⟨⟨⟨5700,7950,1796,67845⟩,5749327563587584,113242283843565⟩,145,6,1,770951,9⟩

theorem cover3092 : Cover (Triangular src3092) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3093 : Request := ⟨⟨⟨4800,6690,1512,173646⟩,3433136573644800,56816483122989⟩,245,6,1,770951,9⟩

theorem cover3093 : Cover (Triangular src3093) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3094 : Request := ⟨⟨⟨325,453,100,3691⟩,1061047500800,1193036697⟩,0,6,1,770951,16⟩

theorem cover3094 : Cover (Triangular src3094) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3095 : Request := ⟨⟨⟨400,558,120,4635⟩,1935519252480,2682384904⟩,2,6,1,770951,16⟩

theorem cover3095 : Cover (Triangular src3095) 2579 2433 [2442, 2474, 2573, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3096 : Request := ⟨⟨⟨470,655,144,5204⟩,3184589537280,5168862572⟩,4,6,1,770951,16⟩

theorem cover3096 : Cover (Triangular src3096) 2579 2433 [2440, 2464, 2536, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3097 : Request := ⟨⟨⟨560,781,172,6628⟩,5388141854720,10440670587⟩,8,6,1,770951,16⟩

theorem cover3097 : Cover (Triangular src3097) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3098 : Request := ⟨⟨⟨825,1150,253,11125⟩,17161575202816,48873782027⟩,20,6,1,770951,16⟩

theorem cover3098 : Cover (Triangular src3098) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3099 : Request := ⟨⟨⟨1450,2022,445,18387⟩,92998964346880,465769321795⟩,40,6,1,770951,16⟩

theorem cover3099 : Cover (Triangular src3099) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3100 : Request := ⟨⟨⟨1450,2021,445,40774⟩,92998964346880,465028319332⟩,65,6,1,770951,16⟩

theorem cover3100 : Cover (Triangular src3100) 2579 2433 [2435, 2443, 2464, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3101 : Request := ⟨⟨⟨2600,3625,783,36629⟩,527755772952576,4733203574232⟩,85,6,1,770951,16⟩

theorem cover3101 : Cover (Triangular src3101) 2579 2433 [2434, 2440, 2456, 2498, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3102 : Request := ⟨⟨⟨4800,6690,1474,149537⟩,3367547627110400,55703383755931⟩,245,6,1,770951,16⟩

theorem cover3102 : Cover (Triangular src3102) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3103 : Request := ⟨⟨⟨6900,9621,2118,94697⟩,9997036108906496,238016971510476⟩,245,6,1,770951,16⟩

theorem cover3103 : Cover (Triangular src3103) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3104 : Request := ⟨⟨⟨8300,11575,2615,92759⟩,17745461310914560,508734991702659⟩,245,6,1,770951,16⟩

theorem cover3104 : Cover (Triangular src3104) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3105 : Request := ⟨⟨⟨275,383,83,2987⟩,635228389376,603020643⟩,0,6,1,770951,26⟩

theorem cover3105 : Cover (Triangular src3105) 2579 2433 [2448, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3106 : Request := ⟨⟨⟨325,453,100,3195⟩,1061047500800,1193036697⟩,1,6,1,770951,26⟩

theorem cover3106 : Cover (Triangular src3106) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3107 : Request := ⟨⟨⟨400,558,120,4267⟩,1935519252480,2682384904⟩,4,6,1,770951,26⟩

theorem cover3107 : Cover (Triangular src3107) 2579 2433 [2442, 2474, 2573, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3108 : Request := ⟨⟨⟨470,655,144,5315⟩,3184589537280,5168862572⟩,8,6,1,770951,26⟩

theorem cover3108 : Cover (Triangular src3108) 2579 2433 [2441, 2468, 2548, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3109 : Request := ⟨⟨⟨690,962,212,7625⟩,10065769922560,23997864317⟩,16,6,1,770951,26⟩

theorem cover3109 : Cover (Triangular src3109) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3110 : Request := ⟨⟨⟨1000,1394,307,12883⟩,30557599170560,105471636407⟩,32,6,1,770951,26⟩

theorem cover3110 : Cover (Triangular src3110) 2579 2433 [2436, 2447, 2477, 2560, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3111 : Request := ⟨⟨⟨1750,2440,537,17437⟩,163381988556800,986966790957⟩,50,6,1,770951,26⟩

theorem cover3111 : Cover (Triangular src3111) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3112 : Request := ⟨⟨⟨1450,2021,445,30737⟩,92998964346880,465028319332⟩,65,6,1,770951,26⟩

theorem cover3112 : Cover (Triangular src3112) 2579 2433 [2435, 2443, 2465, 2523, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3113 : Request := ⟨⟨⟨2600,3625,819,27218⟩,546063062138880,4901614794409⟩,85,6,1,770951,26⟩

theorem cover3113 : Cover (Triangular src3113) 2579 2433 [2434, 2440, 2455, 2494, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3114 : Request := ⟨⟨⟨4800,6690,1512,109110⟩,3433136573644800,56816483122989⟩,245,6,1,770951,26⟩

theorem cover3114 : Cover (Triangular src3114) 2579 2433 [2434, 2439, 2452, 2485, 2570, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3115 : Request := ⟨⟨⟨6900,9621,2118,74442⟩,9997036108906496,238016971510476⟩,245,6,1,770951,26⟩

theorem cover3115 : Cover (Triangular src3115) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3116 : Request := ⟨⟨⟨275,383,83,2196⟩,635228389376,603020643⟩,0,6,1,770951,41⟩

theorem cover3116 : Cover (Triangular src3116) 2579 2433 [2448, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3117 : Request := ⟨⟨⟨325,453,98,2467⟩,1045036793856,1174588250⟩,1,6,1,770951,41⟩

theorem cover3117 : Cover (Triangular src3117) 2579 2433 [2445, 2488, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3118 : Request := ⟨⟨⟨325,453,98,2648⟩,1045036793856,1174588250⟩,2,6,1,770951,41⟩

theorem cover3118 : Cover (Triangular src3118) 2579 2433 [2445, 2488, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3119 : Request := ⟨⟨⟨325,453,100,2779⟩,1061047500800,1193036697⟩,3,6,1,770951,41⟩

theorem cover3119 : Cover (Triangular src3119) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3120 : Request := ⟨⟨⟨400,558,123,3437⟩,1971918995456,2734096379⟩,6,6,1,770951,41⟩

theorem cover3120 : Cover (Triangular src3120) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3121 : Request := ⟨⟨⟨560,781,172,4950⟩,5388141854720,10440670587⟩,13,6,1,770951,41⟩

theorem cover3121 : Cover (Triangular src3121) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical36. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src3122 : Request := ⟨⟨⟨1200,1673,378,10568⟩,53798525730816,222977190790⟩,40,6,1,770951,41⟩

theorem cover3122 : Cover (Triangular src3122) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3123 : Request := ⟨⟨⟨1450,2021,445,19132⟩,92998964346880,465028319332⟩,65,6,1,770951,41⟩

theorem cover3123 : Cover (Triangular src3123) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3124 : Request := ⟨⟨⟨1750,2440,537,16270⟩,163381988556800,986966790957⟩,65,6,1,770951,41⟩

theorem cover3124 : Cover (Triangular src3124) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3125 : Request := ⟨⟨⟨4800,6692,1474,42990⟩,3367547627110400,55757027345056⟩,190,6,1,770951,41⟩

theorem cover3125 : Cover (Triangular src3125) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3126 : Request := ⟨⟨⟨4800,6690,1512,66149⟩,3433136573644800,56816483122989⟩,245,6,1,770951,41⟩

theorem cover3126 : Cover (Triangular src3126) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3127 : Request := ⟨⟨⟨556,772,170,5588⟩,5255817068544,9968090926⟩,10,6,2,770950,2⟩

theorem cover3127 : Cover (Triangular src3127) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3128 : Request := ⟨⟨⟨556,772,170,5533⟩,5255817068544,9968090926⟩,10,6,2,770950,3⟩

theorem cover3128 : Cover (Triangular src3128) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3129 : Request := ⟨⟨⟨556,772,170,5423⟩,5255817068544,9968090926⟩,10,6,2,770950,5⟩

theorem cover3129 : Cover (Triangular src3129) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3130 : Request := ⟨⟨⟨556,772,170,5156⟩,5255817068544,9968090926⟩,10,6,2,770950,10⟩

theorem cover3130 : Cover (Triangular src3130) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3131 : Request := ⟨⟨⟨556,772,170,4806⟩,5255817068544,9968090926⟩,10,6,2,770950,17⟩

theorem cover3131 : Cover (Triangular src3131) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3132 : Request := ⟨⟨⟨556,772,170,4358⟩,5255817068544,9968090926⟩,10,6,2,770950,27⟩

theorem cover3132 : Cover (Triangular src3132) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3133 : Request := ⟨⟨⟨556,772,170,3832⟩,5255817068544,9968090926⟩,10,6,2,770950,42⟩

theorem cover3133 : Cover (Triangular src3133) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3134 : Request := ⟨⟨⟨325,453,100,4013⟩,1061047500800,1193036697⟩,0,7,1,899443,1⟩

theorem cover3134 : Cover (Triangular src3134) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3135 : Request := ⟨⟨⟨325,453,100,4313⟩,1061047500800,1193036697⟩,1,7,1,899443,1⟩

theorem cover3135 : Cover (Triangular src3135) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3136 : Request := ⟨⟨⟨325,453,98,4784⟩,1045036793856,1174588250⟩,2,7,1,899443,1⟩

theorem cover3136 : Cover (Triangular src3136) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3137 : Request := ⟨⟨⟨400,558,123,5475⟩,1971918995456,2734096379⟩,4,7,1,899443,1⟩

theorem cover3137 : Cover (Triangular src3137) 2579 2433 [2442, 2473, 2568, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3138 : Request := ⟨⟨⟨560,781,172,7147⟩,5388141854720,10440670587⟩,8,7,1,899443,1⟩

theorem cover3138 : Cover (Triangular src3138) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3139 : Request := ⟨⟨⟨690,962,212,9040⟩,10065769922560,23997864317⟩,13,7,1,899443,1⟩

theorem cover3139 : Cover (Triangular src3139) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3140 : Request := ⟨⟨⟨1000,1395,315,12039⟩,31157463285760,107844841957⟩,20,7,1,899443,1⟩

theorem cover3140 : Cover (Triangular src3140) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3141 : Request := ⟨⟨⟨1200,1673,368,16391⟩,52718727069696,218387554859⟩,32,7,1,899443,1⟩

theorem cover3141 : Cover (Triangular src3141) 2579 2433 [2436, 2446, 2473, 2547, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3142 : Request := ⟨⟨⟨1750,2440,537,23463⟩,163381988556800,986966790957⟩,50,7,1,899443,1⟩

theorem cover3142 : Cover (Triangular src3142) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3143 : Request := ⟨⟨⟨3200,4462,982,46573⟩,997767489781760,11020095796464⟩,110,7,1,899443,1⟩

theorem cover3143 : Cover (Triangular src3143) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3144 : Request := ⟨⟨⟨8300,11575,2615,101037⟩,17745461310914560,508734991702659⟩,245,7,1,899443,1⟩

theorem cover3144 : Cover (Triangular src3144) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3145 : Request := ⟨⟨⟨325,453,100,3952⟩,1061047500800,1193036697⟩,0,7,1,899443,2⟩

theorem cover3145 : Cover (Triangular src3145) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3146 : Request := ⟨⟨⟨325,453,98,4351⟩,1045036793856,1174588250⟩,1,7,1,899443,2⟩

theorem cover3146 : Cover (Triangular src3146) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3147 : Request := ⟨⟨⟨325,453,98,5136⟩,1045036793856,1174588250⟩,3,7,1,899443,2⟩

theorem cover3147 : Cover (Triangular src3147) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3148 : Request := ⟨⟨⟨470,655,148,6836⟩,3250957582336,5279398867⟩,8,7,1,899443,2⟩

theorem cover3148 : Cover (Triangular src3148) 2579 2433 [2440, 2464, 2536, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3149 : Request := ⟨⟨⟨690,962,208,9144⟩,9921631092736,23645774460⟩,13,7,1,899443,2⟩

theorem cover3149 : Cover (Triangular src3149) 2579 2433 [2438, 2455, 2504, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3150 : Request := ⟨⟨⟨825,1150,260,11365⟩,17518948515840,49918096074⟩,20,7,1,899443,2⟩

theorem cover3150 : Cover (Triangular src3150) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3151 : Request := ⟨⟨⟨1750,2440,537,23105⟩,163381988556800,986966790957⟩,50,7,1,899443,2⟩

theorem cover3151 : Cover (Triangular src3151) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3152 : Request := ⟨⟨⟨1750,2439,537,45432⟩,163381988556800,985665319192⟩,85,7,1,899443,2⟩

theorem cover3152 : Cover (Triangular src3152) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3153 : Request := ⟨⟨⟨3950,5507,1244,58495⟩,1913299978158080,26084011577468⟩,145,7,1,899443,2⟩

theorem cover3153 : Cover (Triangular src3153) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3154 : Request := ⟨⟨⟨6900,9621,2174,96095⟩,10196763128627200,242895948111878⟩,245,7,1,899443,2⟩

theorem cover3154 : Cover (Triangular src3154) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3155 : Request := ⟨⟨⟨275,383,84,3725⟩,640970915840,608607683⟩,0,7,1,899443,4⟩

theorem cover3155 : Cover (Triangular src3155) 2579 2433 [2447, 2499, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3156 : Request := ⟨⟨⟨325,453,98,4219⟩,1045036793856,1174588250⟩,1,7,1,899443,4⟩

theorem cover3156 : Cover (Triangular src3156) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical37. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src3157 : Request := ⟨⟨⟨325,453,98,4568⟩,1045036793856,1174588250⟩,2,7,1,899443,4⟩

theorem cover3157 : Cover (Triangular src3157) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3158 : Request := ⟨⟨⟨325,453,98,5473⟩,1045036793856,1174588250⟩,4,7,1,899443,4⟩

theorem cover3158 : Cover (Triangular src3158) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3159 : Request := ⟨⟨⟨470,655,144,6690⟩,3184589537280,5168862572⟩,8,7,1,899443,4⟩

theorem cover3159 : Cover (Triangular src3159) 2579 2433 [2440, 2464, 2536, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3160 : Request := ⟨⟨⟨825,1150,253,11139⟩,17161575202816,48873782027⟩,20,7,1,899443,4⟩

theorem cover3160 : Cover (Triangular src3160) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3161 : Request := ⟨⟨⟨825,1150,253,17888⟩,17161575202816,48873782027⟩,32,7,1,899443,4⟩

theorem cover3161 : Cover (Triangular src3161) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3162 : Request := ⟨⟨⟨1450,2022,445,18660⟩,92998964346880,465769321795⟩,40,7,1,899443,4⟩

theorem cover3162 : Cover (Triangular src3162) 2579 2433 [2435, 2443, 2465, 2524, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3163 : Request := ⟨⟨⟨2600,3623,798,88020⟩,535425056505856,4795161706555⟩,145,7,1,899443,4⟩

theorem cover3163 : Cover (Triangular src3163) 2579 2433 [2434, 2439, 2452, 2486, 2576, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3164 : Request := ⟨⟨⟨3950,5507,1213,57467⟩,1877062482395136,25577387039299⟩,145,7,1,899443,4⟩

theorem cover3164 : Cover (Triangular src3164) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3165 : Request := ⟨⟨⟨6900,9621,2118,94423⟩,9997036108906496,238016971510476⟩,245,7,1,899443,4⟩

theorem cover3165 : Cover (Triangular src3165) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3166 : Request := ⟨⟨⟨325,453,100,3537⟩,1061047500800,1193036697⟩,0,7,1,899443,9⟩

theorem cover3166 : Cover (Triangular src3166) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3167 : Request := ⟨⟨⟨325,453,98,3896⟩,1045036793856,1174588250⟩,1,7,1,899443,9⟩

theorem cover3167 : Cover (Triangular src3167) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3168 : Request := ⟨⟨⟨325,453,98,4596⟩,1045036793856,1174588250⟩,3,7,1,899443,9⟩

theorem cover3168 : Cover (Triangular src3168) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3169 : Request := ⟨⟨⟨470,655,148,6108⟩,3250957582336,5279398867⟩,8,7,1,899443,9⟩

theorem cover3169 : Cover (Triangular src3169) 2579 2433 [2441, 2467, 2545, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3170 : Request := ⟨⟨⟨825,1150,260,10158⟩,17518948515840,49918096074⟩,20,7,1,899443,9⟩

theorem cover3170 : Cover (Triangular src3170) 2579 2433 [2437, 2451, 2490, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3171 : Request := ⟨⟨⟨1000,1393,307,31947⟩,30557599170560,105228376929⟩,50,7,1,899443,9⟩

theorem cover3171 : Cover (Triangular src3171) 2579 2433 [2436, 2447, 2477, 2559, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3172 : Request := ⟨⟨⟨2100,2928,645,25686⟩,282396798484480,2046887686018⟩,65,7,1,899443,9⟩

theorem cover3172 : Cover (Triangular src3172) 2579 2433 [2434, 2440, 2456, 2498, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3173 : Request := ⟨⟨⟨3200,4459,1008,118544⟩,1017717693874176,11221829825062⟩,190,7,1,899443,9⟩

theorem cover3173 : Cover (Triangular src3173) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3174 : Request := ⟨⟨⟨5700,7948,1750,68638⟩,5637370734182400,110890906752819⟩,190,7,1,899443,9⟩

theorem cover3174 : Cover (Triangular src3174) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3175 : Request := ⟨⟨⟨3950,5504,1244,174005⟩,1913299978158080,26038250013848⟩,245,7,1,899443,9⟩

theorem cover3175 : Cover (Triangular src3175) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3176 : Request := ⟨⟨⟨325,453,100,3154⟩,1061047500800,1193036697⟩,0,7,1,899443,16⟩

theorem cover3176 : Cover (Triangular src3176) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3177 : Request := ⟨⟨⟨325,453,98,3473⟩,1045036793856,1174588250⟩,1,7,1,899443,16⟩

theorem cover3177 : Cover (Triangular src3177) 2579 2433 [2445, 2488, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3178 : Request := ⟨⟨⟨325,453,98,3755⟩,1045036793856,1174588250⟩,2,7,1,899443,16⟩

theorem cover3178 : Cover (Triangular src3178) 2579 2433 [2445, 2488, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3179 : Request := ⟨⟨⟨400,558,123,4298⟩,1971918995456,2734096379⟩,4,7,1,899443,16⟩

theorem cover3179 : Cover (Triangular src3179) 2579 2433 [2442, 2473, 2568, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3180 : Request := ⟨⟨⟨470,655,148,5427⟩,3250957582336,5279398867⟩,8,7,1,899443,16⟩

theorem cover3180 : Cover (Triangular src3180) 2579 2433 [2441, 2468, 2548, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3181 : Request := ⟨⟨⟨690,962,212,7913⟩,10065769922560,23997864317⟩,16,7,1,899443,16⟩

theorem cover3181 : Cover (Triangular src3181) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3182 : Request := ⟨⟨⟨1200,1673,368,15403⟩,52718727069696,218387554859⟩,40,7,1,899443,16⟩

theorem cover3182 : Cover (Triangular src3182) 2579 2433 [2436, 2446, 2474, 2550, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3183 : Request := ⟨⟨⟨1750,2439,537,35878⟩,163381988556800,985665319192⟩,85,7,1,899443,16⟩

theorem cover3183 : Cover (Triangular src3183) 2579 2433 [2435, 2443, 2464, 2520, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3184 : Request := ⟨⟨⟨3950,5507,1244,46448⟩,1913299978158080,26084011577468⟩,145,7,1,899443,16⟩

theorem cover3184 : Cover (Triangular src3184) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3185 : Request := ⟨⟨⟨3200,4459,1008,104380⟩,1017717693874176,11221829825062⟩,190,7,1,899443,16⟩

theorem cover3185 : Cover (Triangular src3185) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3186 : Request := ⟨⟨⟨6900,9621,2174,76395⟩,10196763128627200,242895948111878⟩,245,7,1,899443,16⟩

theorem cover3186 : Cover (Triangular src3186) 2579 2433 [2433, 2436, 2444, 2464, 2516, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3187 : Request := ⟨⟨⟨225,314,69,2653⟩,353440890880,276676118⟩,0,7,1,899443,26⟩

theorem cover3187 : Cover (Triangular src3187) 2579 2433 [2452, 2525, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3188 : Request := ⟨⟨⟨275,383,83,2891⟩,635228389376,603020643⟩,1,7,1,899443,26⟩

theorem cover3188 : Cover (Triangular src3188) 2579 2433 [2448, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3189 : Request := ⟨⟨⟨325,453,100,3339⟩,1061047500800,1193036697⟩,3,7,1,899443,26⟩

theorem cover3189 : Cover (Triangular src3189) 2579 2433 [2445, 2487, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3190 : Request := ⟨⟨⟨400,558,123,4125⟩,1971918995456,2734096379⟩,6,7,1,899443,26⟩

theorem cover3190 : Cover (Triangular src3190) 2579 2433 [2442, 2473, 2568, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3191 : Request := ⟨⟨⟨560,781,172,5942⟩,5388141854720,10440670587⟩,13,7,1,899443,26⟩

theorem cover3191 : Cover (Triangular src3191) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockPhysical38. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.Stock6971Physical

open MidJoinStockWindow

def src3192 : Request := ⟨⟨⟨1000,1394,307,10864⟩,30557599170560,105471636407⟩,32,7,1,899443,26⟩

theorem cover3192 : Cover (Triangular src3192) 2579 2433 [2436, 2447, 2477, 2560, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3193 : Request := ⟨⟨⟨2600,3624,798,32048⟩,535425056505856,4799424311630⟩,110,7,1,899443,26⟩

theorem cover3193 : Cover (Triangular src3193) 2579 2433 [2434, 2439, 2453, 2489, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3194 : Request := ⟨⟨⟨2600,3623,819,56773⟩,546063062138880,4892906717079⟩,145,7,1,899443,26⟩

theorem cover3194 : Cover (Triangular src3194) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3195 : Request := ⟨⟨⟨3200,4459,1008,85010⟩,1017717693874176,11221829825062⟩,190,7,1,899443,26⟩

theorem cover3195 : Cover (Triangular src3195) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3196 : Request := ⟨⟨⟨4800,6692,1512,50693⟩,3433136573644800,56871238465897⟩,190,7,1,899443,26⟩

theorem cover3196 : Cover (Triangular src3196) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3197 : Request := ⟨⟨⟨3950,5504,1244,124298⟩,1913299978158080,26038250013848⟩,245,7,1,899443,26⟩

theorem cover3197 : Cover (Triangular src3197) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3198 : Request := ⟨⟨⟨225,314,68,2104⟩,349597597696,273591980⟩,0,7,1,899443,41⟩

theorem cover3198 : Cover (Triangular src3198) 2579 2433 [2453, 2530, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3199 : Request := ⟨⟨⟨275,383,83,2284⟩,635228389376,603020643⟩,1,7,1,899443,41⟩

theorem cover3199 : Cover (Triangular src3199) 2579 2433 [2448, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3200 : Request := ⟨⟨⟨275,383,83,2499⟩,635228389376,603020643⟩,2,7,1,899443,41⟩

theorem cover3200 : Cover (Triangular src3200) 2579 2433 [2448, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3201 : Request := ⟨⟨⟨325,453,98,2931⟩,1045036793856,1174588250⟩,4,7,1,899443,41⟩

theorem cover3201 : Cover (Triangular src3201) 2579 2433 [2445, 2488, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3202 : Request := ⟨⟨⟨400,558,123,3697⟩,1971918995456,2734096379⟩,8,7,1,899443,41⟩

theorem cover3202 : Cover (Triangular src3202) 2579 2433 [2442, 2473, 2569, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3203 : Request := ⟨⟨⟨690,962,212,6110⟩,10065769922560,23997864317⟩,20,7,1,899443,41⟩

theorem cover3203 : Cover (Triangular src3203) 2579 2433 [2438, 2455, 2503, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3204 : Request := ⟨⟨⟨1200,1673,378,12583⟩,53798525730816,222977190790⟩,50,7,1,899443,41⟩

theorem cover3204 : Cover (Triangular src3204) 2579 2433 [2436, 2447, 2476, 2555, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3205 : Request := ⟨⟨⟨3200,4461,982,32563⟩,997767489781760,11012145571636⟩,145,7,1,899443,41⟩

theorem cover3205 : Cover (Triangular src3205) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3206 : Request := ⟨⟨⟨3200,4459,1008,59468⟩,1017717693874176,11221829825062⟩,190,7,1,899443,41⟩

theorem cover3206 : Cover (Triangular src3206) 2579 2433 [2434, 2439, 2452, 2486, 2575, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3207 : Request := ⟨⟨⟨3950,5504,1244,85612⟩,1913299978158080,26038250013848⟩,245,7,1,899443,41⟩

theorem cover3207 : Cover (Triangular src3207) 2579 2433 [2434, 2439, 2452, 2486, 2574, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3208 : Request := ⟨⟨⟨5700,7946,1796,51085⟩,5749327563587584,113058766636997⟩,245,7,1,899443,41⟩

theorem cover3208 : Cover (Triangular src3208) 2579 2433 [2434, 2439, 2452, 2485, 2571, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3209 : Request := ⟨⟨⟨556,772,170,5283⟩,5255817068544,9968090926⟩,10,7,2,899442,2⟩

theorem cover3209 : Cover (Triangular src3209) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3210 : Request := ⟨⟨⟨556,772,170,5236⟩,5255817068544,9968090926⟩,10,7,2,899442,3⟩

theorem cover3210 : Cover (Triangular src3210) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3211 : Request := ⟨⟨⟨556,772,170,5142⟩,5255817068544,9968090926⟩,10,7,2,899442,5⟩

theorem cover3211 : Cover (Triangular src3211) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3212 : Request := ⟨⟨⟨556,772,170,4913⟩,5255817068544,9968090926⟩,10,7,2,899442,10⟩

theorem cover3212 : Cover (Triangular src3212) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3213 : Request := ⟨⟨⟨556,772,170,4612⟩,5255817068544,9968090926⟩,10,7,2,899442,17⟩

theorem cover3213 : Cover (Triangular src3213) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3214 : Request := ⟨⟨⟨556,772,170,4227⟩,5255817068544,9968090926⟩,10,7,2,899442,27⟩

theorem cover3214 : Cover (Triangular src3214) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3215 : Request := ⟨⟨⟨556,772,170,3769⟩,5255817068544,9968090926⟩,10,7,2,899442,42⟩

theorem cover3215 : Cover (Triangular src3215) 2579 2433 [2439, 2460, 2521, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3216 : Request := ⟨⟨⟨556,772,170,5011⟩,5255817068544,9968090926⟩,10,8,2,1027934,2⟩

theorem cover3216 : Cover (Triangular src3216) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3217 : Request := ⟨⟨⟨556,772,170,4970⟩,5255817068544,9968090926⟩,10,8,2,1027934,3⟩

theorem cover3217 : Cover (Triangular src3217) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3218 : Request := ⟨⟨⟨556,772,170,4890⟩,5255817068544,9968090926⟩,10,8,2,1027934,5⟩

theorem cover3218 : Cover (Triangular src3218) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3219 : Request := ⟨⟨⟨556,772,170,4695⟩,5255817068544,9968090926⟩,10,8,2,1027934,10⟩

theorem cover3219 : Cover (Triangular src3219) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3220 : Request := ⟨⟨⟨556,772,170,4438⟩,5255817068544,9968090926⟩,10,8,2,1027934,17⟩

theorem cover3220 : Cover (Triangular src3220) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3221 : Request := ⟨⟨⟨556,772,170,4108⟩,5255817068544,9968090926⟩,10,8,2,1027934,27⟩

theorem cover3221 : Cover (Triangular src3221) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src3222 : Request := ⟨⟨⟨556,772,170,3710⟩,5255817068544,9968090926⟩,10,8,2,1027934,42⟩

theorem cover3222 : Cover (Triangular src3222) 2579 2433 [2439, 2459, 2518, 2579] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.Stock6971Physical

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinRect. -/
section PackedOriginalSource


set_option Elab.async false

section Z6969Source0850
set_option autoImplicit true
namespace Checkpoint.EarlyJoinRect
noncomputable section
open Research6966
open Finset
open K1_14 (L Shape Equation SeedBound)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent SeedField)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree)
open Checkpoint.MidJoinStockWindow (Request Triangular Rectangle Cover agreement top)
open PadeNativeQuotient (Native)
open HelperAvoidance (debitAt rectSlots)
open HelperWindowIntervals (box axis)
open HelperWindowNative (orient)
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

open Checkpoint.MidJoinStockWindow.TerminalWitness (Fits)

theorem seeded_of_positive {G : K1_14.Jet} (pos : 0 < seedDegree G) : UsesSeed G := by
  unfold UsesSeed
  by_contra! lost
  exact (Nat.not_le_of_lt pos) ((K1_14_2_2_2_1.seedDegree_le G 0).mpr lost)
private theorem room {b:Request} {first last h:ℕ} {env:Shape} (fit:Fits b first last env)
    (lo:first≤h) (hi:h≤131070) :
    b.shape.B*(131071-h)≤top b h ∧ 0<top b h ∧ top b h-1+2*h*b.reserve<b.shape.m*agreement := by
  have v:=Lower6960.HelperSource.width_at_height b.bank agreement first h b.reserve lo (by omega) fit.push fit.wide
  change b.shape.B*(131071-h)<top b h at v
  have nt:0<top b h:=(Nat.zero_le _).trans_lt v
  refine ⟨v.le,nt,?_⟩
  change 0<b.shape.m*agreement-2*h*b.reserve at nt
  change b.shape.m*agreement-2*h*b.reserve-1+2*h*b.reserve<b.shape.m*agreement
  omega

private theorem area_orient (narrow : Fin 2) (U : Fin 2 → ℕ) :
    KoalaRect.area (orient narrow U) = KoalaRect.area U := by
  fin_cases narrow
  · change (U 1+1)*(U 0+1) = (U 0+1)*(U 1+1)
    exact Nat.mul_comm _ _
  · rfl

private theorem sum_orient (narrow : Fin 2) (U : Fin 2 → ℕ) :
    orient narrow U 0+orient narrow U 1 = U 0+U 1 := by
  fin_cases narrow
  · change U 1+U 0=U 0+U 1
    exact Nat.add_comm _ _
  · rfl

private theorem slots_orient (narrow : Fin 2) (U d : Fin 2 → ℕ) :
    rectSlots (orient narrow U) (orient narrow d) = rectSlots U d := by
  funext k
  have fit : (∀ z,k*orient narrow d z ≤ orient narrow U z) ↔ (∀ z,k*d z ≤ U z) := by
    fin_cases narrow
    · constructor <;> intro h z <;> fin_cases z
      · exact h 1
      · exact h 0
      · exact h 1
      · exact h 0
    · constructor <;> intro h z <;> fin_cases z
      · exact h 0
      · exact h 1
      · exact h 0
      · exact h 1
  unfold rectSlots
  by_cases room : ∀ z,k*d z ≤ U z
  · rw [ite_eq_left (fit.mpr room),ite_eq_left room]
    have eq : (fun z => orient narrow U z-k*orient narrow d z) =
        orient narrow (fun z => U z-k*d z) := by
      funext z
      by_cases same : z=narrow <;> simp only [orient,same,ite_true,ite_false]
    rw [eq,area_orient]
  · rw [ite_eq_right (fun h => room (fit.mp h)),ite_eq_right room]


theorem rectangle {b:Request} {first last h v:ℕ} {env:Shape} (fits:Fits b first last env) {ends:List ℕ}
    (checked:Cover (Rectangle b v) last first ends) (vfit:v≤b.shape.U)
    (lo:first≤h) (hi:h≤last) (pos:0<h) (legal:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {S:Finset Surface} {H:Equation} (project:NativeWitnessBank.witnessed N S H)
    (degree:G.graphDegree=b.jet) (seeded:UsesSeed N.poly)
    (physical:b.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (j:Fin 2) (low:b.seed≤PadeNativeQuotient.axis N.poly j) (width:Fin 2→ℕ)
    (high:∀ k i z,((N.poly.coeff k).coeff i).degreeOf z≤width z)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement env q) :
    (b.reserve+1)*H.natDegree≤b.shape.B+(G.graphDegree-1)*b.shape.J ∧
    (b.reserve+1)*KoalaRect.axisDegree H j≤v+b.shape.J*width j := by
  obtain ⟨l,r,lh,hr,rt,cert⟩:=Checkpoint.MidJoinStockWindow.covered checked lo hi
  have s:=Checkpoint.MidJoinStockWindow.rectangle_positive b v pos lh hr (fits.narrow.trans_le (Nat.sub_le_sub_left rt _))
    (fits.slope ▸ Nat.zero_lt_one) cert
  rw [←degree,fits.slope] at s
  obtain ⟨wide,nt,cut⟩:=room fits lo legal
  let U:=orient j (box b.shape.U v)
  let lower:=orient j (axis b.seed)
  have slots:U 0+U 1≤b.shape.U:=by
    dsimp only [U];rw [sum_orient];change b.shape.U-v+v≤b.shape.U;rw [Nat.sub_add_cancel vfit]
  have low' z:lower z≤PadeNativeQuotient.axis N.poly z:=by
    by_cases eq:z=j
    · subst z;simpa [lower,orient,axis] using low
    · simp [lower,orient,axis,eq]
  have cost:KoalaRect.rectDebit h b.bank.nodeRows b.bank.poleMoment U+
      (∑ W∈range (top b h),debitAt b.shape h (top b h) W G.graphDegree 1 b.weight (rectSlots U lower)) <
      KoalaRect.area U*K1_14.shapeSum b.shape (fun q k=>top b h+k-q*(131071-h)):=by
    dsimp only [U,lower]
    rw [KoalaRect.rectDebit,area_orient,sum_orient,slots_orient]
    exact s
  have d:=NativeWitnessBank.rectangle pos legal Crt word N gp phys project U lower width seeded
    fits.seedChar fits.rank.moment.2 physical low' high slots wide nt fits.rank.nodes.le fits.rank.moment.1
    cost cut fits.shape fits.order geo pass
  exact ⟨d.1,by simpa [U,orient,box] using d.2 j⟩

end
end Checkpoint.EarlyJoinRect
end Z6969Source0850

end PackedOriginalSource

end Merged_CP_Batch_MidJoinStockPhysical32_a582b04017a8037b
