import ProximityPrize.SubmissionBinaryLower.BetaKernel_j3_I_all
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace RowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r5908 : Row := ⟨(n 0 (n 0 z (n 0 z (n (-1) z z))) (n 0 z (n 0 z (n 16 z z)))), .le⟩
def r5909 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) (n 2 z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) (n 1 z z)))), .le⟩
def r5910 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 4 z z) z) z)) z), .le⟩
def r5911 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n (-8) z z) z) (n (-2) z z)))), .le⟩
def r5912 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-4) z z) z) z))), .le⟩
def r5913 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 (n 0 z (n 0 (n 16 z z) z)) z)), .le⟩
def r5914 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 (n 2 z z) z)) z) (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 (n 1 z z) z)) z)), .le⟩
def r5915 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) (n 0 z (n 0 (n (-1) z z) z))) z), .le⟩
def r5916 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 z (n 0 (n 1 z z) z)) z)), .le⟩
def r5917 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 (n 0 z (n (-4) z z)) (n 0 (n (-2) z z) z)) (n 0 z (n 0 (n (-1) z z) z)))), .le⟩
def r5918 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 z (n 0 (n (-1) z z) z)))), .le⟩
def r5919 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) (n 0 z (n 0 (n 0 z (n 16 z z)) z))), .le⟩
def r5920 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) (n 0 z (n (-1) z z)))) (n 0 z (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))))), .le⟩
def r5921 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) (n 0 z (n 0 z (n 4 z z)))) z), .le⟩
def r5922 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 (n 0 z (n (-8) z z)) (n 0 z (n 2 z z)))) (n 0 (n 0 z (n 0 z (n (-1) z z))) (n 0 z (n 0 z (n 4 z z))))), .eq⟩
def r5923 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 16 z z) z) z) z) z)), .le⟩
def r5924 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)), .le⟩
def r5925 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)), .le⟩
def r5926 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) (n 0 (n 0 (n 5 z z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))), .le⟩
def r5927 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) (n 0 (n 0 (n (-1) z z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n (-1) z z) z) z)) z)), .le⟩
def r5928 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z), .le⟩
def r5929 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)), .le⟩
def r5930 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 16 z z) z) z)))), .le⟩
def r5931 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))), .le⟩
def r5932 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))), .le⟩
def r5933 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 (n 0 z (n 0 (n 5 z z) z)) (n 0 (n 0 (n (-8) z z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)), .le⟩
def r5934 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 2 z z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 1 z z) z) z)))), .le⟩
def r5935 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)), .eq⟩
def r5936 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 (n 0 z (n 0 (n (-8) z z) z)) (n 0 (n 0 (n (-2) z z) z) z)))), .le⟩
def r5937 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))), .le⟩
def r5938 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 16 z z) z))) z)), .le⟩
def r5939 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)), .le⟩
def r5940 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)), .le⟩
def r5941 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) (n 0 z (n 0 (n (-8) z z) z))) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))), .le⟩
def r5942 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) (n 0 z (n 0 (n 2 z z) z))) z) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) (n 0 z (n 0 (n 1 z z) z))) z)), .le⟩
def r5943 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))), .eq⟩
def r5944 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)), .le⟩
def r5945 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) (n 0 z (n 0 (n (-2) z z) z))) (n 0 z (n 0 z (n 0 (n (-1) z z) z))))), .le⟩
def r5946 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) (n 0 z (n 0 z (n 0 (n (-1) z z) z))))), .le⟩
def r5947 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 16 z z)) z) z))), .le⟩
def r5948 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))), .le⟩
def r5949 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) (n 0 z (n 0 (n 0 z (n 1 z z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))), .le⟩
def r5950 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) (n 0 (n 0 (n 0 z (n (-8) z z)) z) (n 0 (n 0 z (n 5 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)), .le⟩
def r5951 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) (n 0 (n 0 z (n (-1) z z)) z))) (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 z (n (-1) z z)) z)))), .le⟩
def r5952 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) (n 0 z (n 0 (n 0 z (n 2 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)), .eq⟩
def r5953 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 0 z (n (-8) z z)) z) (n 0 (n 0 z (n 2 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) (n 0 z (n 0 (n 0 z (n 4 z z)) z)))), .eq⟩
def r5954 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 16 z z))) z) z)), .le⟩
def r5955 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)), .le⟩
def r5956 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)), .le⟩
def r5957 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) (n 0 z (n 0 z (n 5 z z)))) (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))), .le⟩
def r5958 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) (n 0 z (n 0 z (n (-1) z z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 z (n (-1) z z)))) z)), .le⟩
def r5959 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))), .eq⟩
def r5960 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 8 z z))) z) (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)), .le⟩
def r5961 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 16 z z)))))), .le⟩
def r5962 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))), .le⟩
def r5963 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z))), .le⟩
def r5964 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) (n 0 z (n 0 z (n (-8) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)), .le⟩
def r5965 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 z (n (-2) z z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))), .eq⟩
def r5966 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-4) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) (n 0 z (n 0 z (n 1 z z)))))), .le⟩
def r5967 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-4) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) (n 0 z (n 0 z (n (-1) z z)))))), .le⟩
def r5968 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) (n 0 z (n 0 z (n (-2) z z)))))), .le⟩
def r5969 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z))), .le⟩
def r5970 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 16 z z) z) z) z)) z)), .le⟩
def r5971 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)), .le⟩
def r5972 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))), .le⟩
def r5973 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)), .eq⟩
def r5974 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))), .le⟩
def r5975 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))), .le⟩
def r5976 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)), .le⟩
def r5977 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))), .le⟩
def r5978 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))), .le⟩
def r5979 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 16 z z) z) z)) z))), .le⟩
def r5980 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))))), .le⟩
def r5981 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) (n 0 z (n 0 (n 0 (n 5 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)), .le⟩
def r5982 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))), .eq⟩
def r5983 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 (n 0 (n 2 z z) z) z))))), .le⟩
def r5984 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))), .le⟩
def r5985 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))))), .eq⟩
def r5986 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 16 z z) z)) z) z) z)), .le⟩
def r5987 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z)), .le⟩
def r5988 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) (n 0 (n 0 z (n 0 (n 5 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))), .le⟩
def r5989 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)), .eq⟩
def r5990 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))), .le⟩
def r5991 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))), .le⟩
def r5992 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z)), .le⟩
def r5993 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 16 z z) z)) z)))), .le⟩
def r5994 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z))), .le⟩
def r5995 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) (n 0 (n 0 z (n 0 (n (-8) z z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)), .le⟩
def r5996 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))), .eq⟩
def r5997 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z))), .le⟩
def r5998 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))), .le⟩
def r5999 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)))), .le⟩
def r6000 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z))), .le⟩
def r6001 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 16 z z) z)))) z)), .le⟩
def r6002 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z)), .le⟩
def r6003 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))), .le⟩
def r6004 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)), .eq⟩
def r6005 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))), .le⟩
def r6006 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)), .le⟩
def r6007 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)), .le⟩
def r6008 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))), .le⟩
def r6009 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))), .le⟩
def r6010 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 16 z z)) z) z) z))), .le⟩
def r6011 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)))), .le⟩
def r6012 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) (n 0 (n 0 (n 0 z (n 5 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)), .le⟩
def r6013 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))), .eq⟩
def r6014 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)))), .le⟩
def r6015 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)))), .le⟩
def r6016 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 4 z z)) z) z)))), .eq⟩
def r6017 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 16 z z)) z)) z) z)), .le⟩
def r6018 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z)), .le⟩
def r6019 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) (n 0 z (n 0 (n 0 z (n 5 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))), .le⟩
def r6020 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z)), .eq⟩
def r6021 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))), .le⟩
def r6022 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z)), .le⟩
def r6023 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z)), .le⟩
def r6024 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 16 z z)) z))))), .le⟩
def r6025 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z))), .le⟩
def r6026 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)), .le⟩
def r6027 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 8 z z)) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z))), .le⟩
def r6028 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))), .le⟩
def r6029 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z))), .le⟩
def r6030 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 16 z z))) z)) z)), .le⟩
def r6031 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z)), .le⟩
def r6032 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 5 z z)))) (n 0 (n 0 z (n 0 z (n (-8) z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))), .le⟩
def r6033 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 8 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z)), .le⟩
def r6034 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z)), .le⟩
def r6035 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))), .le⟩
def r6036 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 3 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))), .le⟩
def r6037 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 16 z z)))) z))), .le⟩
def r6038 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))))), .le⟩
def r6039 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) (n 0 z (n 0 z (n 0 z (n 5 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)), .le⟩
def r6040 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 8 z z)))) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))))), .le⟩
def r6041 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) (n 0 z (n 0 z (n 0 z (n 2 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z))))))), .eq⟩
def r6042 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 16 z z) z) z) z) z) z) z)), .le⟩
def r6043 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z)), .le⟩
def r6044 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))), .le⟩
def r6045 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z)), .le⟩
def r6046 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 16 z z) z) z) z) z)))), .le⟩
def r6047 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z))), .le⟩
def r6048 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)), .le⟩
def r6049 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z))), .le⟩
def r6050 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z)) z))), .eq⟩
def r6051 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)))), .le⟩
def r6052 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z))), .le⟩
def r6053 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 16 z z) z) z) z))) z)), .le⟩
def r6054 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z)), .le⟩
def r6055 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))), .le⟩
def r6056 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z)), .le⟩
def r6057 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))), .eq⟩
def r6058 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z)), .le⟩
def r6059 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))), .le⟩
def r6060 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))), .le⟩
def r6061 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 16 z z) z) z)) z) z))), .le⟩
def r6062 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)))), .le⟩
def r6063 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)), .le⟩
def r6064 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))), .le⟩
def r6065 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z)))), .eq⟩
def r6066 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 16 z z) z) z))) z) z)), .le⟩
def r6067 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z)), .le⟩
def r6068 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))), .le⟩
def r6069 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)), .le⟩
def r6070 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))), .eq⟩
def r6071 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z)), .le⟩
def r6072 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 13 z z)) z) z) z) z) z)), .le⟩
def r6073 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 20 z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-7) z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-3) z z)) z) z) z) z) z)), .le⟩
def r6074 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 16 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))), .le⟩
def r6075 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)))), .le⟩
def r6076 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) z), .le⟩
def r6077 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)))), .le⟩
def r6078 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 16 z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)), .le⟩
def r6079 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) z)), .le⟩
def r6080 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 6 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))), .le⟩
def r6081 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) z)), .le⟩
def r6082 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)), .le⟩
def r6083 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 4 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z), .le⟩
def r6084 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))), .le⟩
def r6085 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))), .le⟩
def r6086 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 16 z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))), .le⟩
def r6087 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z))), .le⟩
def r6088 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 6 z z)) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z))))), .le⟩
def r6089 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z))), .le⟩
def r6090 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))))), .le⟩
def r6091 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)))) z), .le⟩
def r6092 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)), .le⟩
def r6093 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z))))), .le⟩
def r6094 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 16 z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z)), .le⟩
def r6095 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z)), .le⟩
def r6096 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 6 z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))), .le⟩
def r6097 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z) z)), .le⟩
def r6098 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z)) z)), .le⟩
def r6099 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z), .le⟩
def r6100 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))), .le⟩
def r6101 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))), .eq⟩
def r6102 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 16 z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z))), .le⟩
def r6103 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))))), .le⟩
def r6104 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 6 z z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z))), .le⟩
def r6105 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))))), .le⟩
def r6106 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))), .le⟩
def r6107 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z)), .eq⟩
def r6108 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))))), .le⟩
def r6109 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 16 z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z)), .le⟩
def r6110 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)) z)), .le⟩
def r6111 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 6 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z))), .le⟩
def r6112 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z)) z)), .le⟩
def r6113 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z)), .le⟩
def r6114 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z))), .eq⟩
def r6115 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 8 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z)) z)), .le⟩
def r6116 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 16 z z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)))), .le⟩
def r6117 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z))), .le⟩
def r6118 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 5 z z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 6 z z))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z)))), .le⟩
def r6119 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z)) z))), .le⟩
def r6120 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z)))), .le⟩
def r6121 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z) z)), .eq⟩
def r6122 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 3 z z))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 4 z z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z)))), .eq⟩
def r6123 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 16 z z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z)), .le⟩
def r6124 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z) z)), .le⟩
def r6125 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 5 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 6 z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))))), .le⟩
def r6126 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z) z)), .le⟩
def r6127 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z))) z)), .le⟩
def r6128 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 8 z z))) z))) z)), .le⟩
def r6129 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))))), .le⟩
def r6130 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))))), .le⟩
def r6131 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 16 z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z))), .le⟩
def r6132 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)))), .le⟩
def r6133 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 6 z z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 5 z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z) z))), .le⟩
def r6134 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)))), .le⟩
def r6135 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)))), .le⟩
def r6136 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 8 z z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)))), .le⟩
def r6137 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)), .le⟩
def r6138 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 16 z z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)), .le⟩
def r6139 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) z)), .le⟩
def r6140 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 6 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))), .le⟩
def r6141 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z)), .le⟩
def r6142 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z)), .le⟩
def r6143 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 8 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z)), .le⟩
def r6144 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))), .le⟩
def r6145 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 3 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))), .eq⟩
def r6146 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 16 z z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))))), .le⟩
def r6147 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z))), .le⟩
def r6148 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 6 z z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z)))))))), .le⟩
def r6149 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z) z))), .le⟩
def r6150 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))))), .le⟩
def r6151 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n (-3) z z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 8 z z)))))))), .eq⟩
def r6152 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z) z))), .le⟩
def r6153 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 16 z z) z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z)), .le⟩
def r6154 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z) z)), .le⟩
def r6155 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 6 z z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))), .le⟩
def r6156 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z) z)), .le⟩
def r6157 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) z)), .le⟩
def r6158 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-3) z z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)))), .eq⟩
def r6159 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z) z)) z)), .le⟩
def r6160 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 16 z z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))), .le⟩
def r6161 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))))), .le⟩
def r6162 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 6 z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)) z))), .le⟩
def r6163 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z))))), .le⟩
def r6164 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))))), .le⟩
def r6165 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-3) z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z))))), .eq⟩
def r6166 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 3 z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z))))), .eq⟩
def r6167 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 16 z z) z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z)), .le⟩
def r6168 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) z)), .le⟩
def r6169 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 6 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))), .le⟩
def r6170 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)) z)), .le⟩
def r6171 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) z)), .eq⟩
def r6172 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)) z)), .le⟩
def r6173 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))), .le⟩
def r6174 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))), .le⟩
def r6175 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 16 z z) z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)))), .le⟩
def r6176 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z))), .le⟩
def r6177 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 6 z z) z) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z)))), .le⟩
def r6178 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z))), .le⟩
def r6179 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)))), .eq⟩
def r6180 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z))), .le⟩
def r6181 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)), .le⟩
def r6182 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)) z)))), .le⟩
def r6183 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 16 z z) z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)), .le⟩
def r6184 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z)), .le⟩
def r6185 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 6 z z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))), .le⟩
def r6186 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z)), .le⟩
def r6187 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) z)), .eq⟩
def r6188 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z)), .le⟩
def r6189 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))), .le⟩
def r6190 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 3 z z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))), .eq⟩
def r6191 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 16 z z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))), .le⟩
def r6192 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)))), .le⟩
def r6193 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 6 z z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z) z))), .le⟩
def r6194 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)))), .le⟩
def r6195 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)))), .eq⟩
def r6196 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z)))), .le⟩
def r6197 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)))), .le⟩
def r6198 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z)))), .le⟩
def r6199 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 16 z z) z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z)), .le⟩
def r6200 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) z)), .le⟩
def r6201 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 6 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))), .le⟩
def r6202 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) z)), .le⟩
def r6203 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) z)), .eq⟩
def r6204 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))), .le⟩
def r6205 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z))), .le⟩
def r6206 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) z)), .le⟩
def r6207 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 16 z z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))), .le⟩
def r6208 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z))), .le⟩
def r6209 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 6 z z) z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z))))), .le⟩
def r6210 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z))), .le⟩
def r6211 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))))), .eq⟩
def r6212 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z))))), .le⟩
def r6213 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z))), .le⟩
def r6214 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z))))), .eq⟩
def r6215 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 13 z z) z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z)), .le⟩
def r6216 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 20 z z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-7) z z) z)) z) z)) z))), .le⟩
def r6217 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))), .le⟩
def r6218 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 16 z z) z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))))), .le⟩
def r6219 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z)) z), .le⟩
def r6220 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z))))), .le⟩
def r6221 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 16 z z) z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)), .le⟩
def r6222 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 3 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))), .le⟩
def r6223 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))) z) z)), .le⟩
def r6224 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z)) z)), .le⟩
def r6225 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z), .le⟩
def r6226 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))), .le⟩
def r6227 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-3) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))), .le⟩
def r6228 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 16 z z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))), .le⟩
def r6229 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 3 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z))) z))), .le⟩
def r6230 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)))))), .le⟩
def r6231 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))))), .le⟩
def r6232 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z))))) z), .le⟩
def r6233 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z)), .le⟩
def r6234 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-3) z z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)))))), .le⟩
def r6235 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 16 z z) z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z)), .le⟩
def r6236 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 3 z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z))), .le⟩
def r6237 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z)) z)), .le⟩
def r6238 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z)), .le⟩
def r6239 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)) z), .le⟩
def r6240 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z))), .le⟩
def r6241 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z))), .eq⟩
def r6242 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 16 z z) z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)))), .le⟩
def r6243 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 3 z z) z))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z)))), .le⟩
def r6244 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z))), .le⟩
def r6245 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z)))), .le⟩
def r6246 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z) z)), .eq⟩
def r6247 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-3) z z) z))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z)) z))), .le⟩
def r6248 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 16 z z) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z)), .le⟩
def r6249 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 3 z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))))), .le⟩
def r6250 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z) z) z)), .le⟩
def r6251 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z))) z)), .le⟩
def r6252 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))))), .eq⟩
def r6253 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-3) z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z))) z)), .le⟩
def r6254 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 16 z z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z))), .le⟩
def r6255 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 3 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) z) z))), .le⟩
def r6256 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)))), .le⟩
def r6257 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)))), .le⟩
def r6258 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)) z)), .eq⟩
def r6259 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z)))) z)))), .eq⟩
def r6260 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 16 z z) z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z)), .le⟩
def r6261 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 3 z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z))), .le⟩
def r6262 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))))) z)), .le⟩
def r6263 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-3) z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))))) z)), .le⟩
def r6264 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z))), .le⟩
def r6265 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-3) z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z))), .le⟩
def r6266 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 16 z z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))))), .le⟩
def r6267 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 3 z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))))))), .le⟩
def r6268 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z))), .le⟩
def r6269 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-3) z z) z))))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z)))))))), .le⟩
def r6270 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) z)), .le⟩
def r6271 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 16 z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z)), .le⟩
def r6272 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)))), .le⟩
def r6273 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)) z) z)), .le⟩
def r6274 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-3) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z) z)) z)), .le⟩
def r6275 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)))), .le⟩
def r6276 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)))), .eq⟩
def r6277 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 16 z z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z))), .le⟩
def r6278 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z)) z))), .le⟩
def r6279 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z))))), .le⟩
def r6280 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z))))), .eq⟩
def r6281 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-3) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z))))), .le⟩
def r6282 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 16 z z)) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z)), .le⟩
def r6283 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))), .le⟩
def r6284 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z)) z)), .le⟩
def r6285 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) z)), .le⟩
def r6286 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z))), .eq⟩
def r6287 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-3) z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z)) z)), .le⟩
def r6288 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 16 z z)) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)))), .le⟩
def r6289 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z)))), .le⟩
def r6290 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) z))), .le⟩
def r6291 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)))), .le⟩
def r6292 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z)) z)))), .eq⟩
def r6293 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 4 z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 4 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z)))), .eq⟩
def r6294 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 16 z z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z)), .le⟩
def r6295 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))))), .le⟩
def r6296 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z) z) z)), .le⟩
def r6297 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z) z) z)), .le⟩
def r6298 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))))), .le⟩
def r6299 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-3) z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))))), .le⟩
def r6300 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 16 z z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z))), .le⟩
def r6301 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z) z) z))), .le⟩
def r6302 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z)))), .le⟩
def r6303 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z)))), .le⟩
def r6304 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) z)), .le⟩
def r6305 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-3) z z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z)))), .le⟩
def r6306 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 16 z z)) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) z)), .le⟩
def r6307 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z))), .le⟩
def r6308 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z))) z)), .le⟩
def r6309 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z))) z)), .le⟩
def r6310 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z))), .le⟩
def r6311 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z))), .eq⟩
def r6312 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 16 z z)) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))))), .le⟩
def r6313 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z))))), .le⟩
def r6314 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z) z))), .le⟩
def r6315 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z))))), .le⟩
def r6316 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-3) z z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z) z))), .le⟩
def r6317 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-3) z z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z) z))), .le⟩
def r6318 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 16 z z)) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z)), .le⟩
def r6319 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 3 z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)))), .le⟩
def r6320 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))) z) z)), .le⟩
def r6321 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)))), .le⟩
def r6322 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z)))), .le⟩
def r6323 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 8 z z)) z))) z)) z)), .le⟩
def r6324 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 16 z z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z))), .le⟩
def r6325 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 3 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))) z))), .le⟩
def r6326 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))))))), .le⟩
def r6327 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))))))), .le⟩
def r6328 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))))))), .le⟩
def r6329 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))))))), .eq⟩
def r6330 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 13 z z))) z)) z)))), .le⟩
def r6331 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-7) z z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 20 z z))) z))) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-11) z z))) z)) z)))), .le⟩
def r6332 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z))) z)) z), .le⟩
def r6333 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 16 z z))) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))) z)), .le⟩
def r6334 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z) z) z)), .le⟩
def r6335 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z) z) z) z), .le⟩
def r6336 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 8 z z))) z)))) z)), .le⟩
def r6337 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 16 z z)))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z))), .le⟩
def r6338 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z)))), .le⟩
def r6339 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 5 z z)))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z) z) z))), .le⟩
def r6340 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z)))), .le⟩
def r6341 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)))), .le⟩
def r6342 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 4 z z)))) z) z))) z), .le⟩
def r6343 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) z)), .le⟩
def r6344 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-6) z z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z) z)))), .le⟩
def r6345 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 16 z z)))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z) z)), .le⟩
def r6346 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z))) z)), .le⟩
def r6347 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 5 z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z))), .le⟩
def r6348 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z))) z)), .le⟩
def r6349 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z)), .le⟩
def r6350 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 4 z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)) z), .le⟩
def r6351 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z))), .le⟩
def r6352 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 8 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z))) z)), .le⟩
def r6353 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 16 z z)))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))))), .le⟩
def r6354 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) z))), .le⟩
def r6355 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z))))), .le⟩
def r6356 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))) z) z))), .le⟩
def r6357 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z))))), .le⟩
def r6358 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z))))) z) z)) z), .le⟩
def r6359 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) z)), .le⟩
def r6360 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 4 z z)))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z))))), .eq⟩
def r6361 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 16 z z))))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) z)), .le⟩
def r6362 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) z) z)), .le⟩
def r6363 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)))), .le⟩
def r6364 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z) z)), .le⟩
def r6365 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z)) z)), .le⟩
def r6366 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z)))), .eq⟩
def r6367 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-6) z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)))), .le⟩
def r6368 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 16 z z)))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z))), .le⟩
def r6369 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))))))), .le⟩
def r6370 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z)))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z)))))) z))), .le⟩
def r6371 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))))))), .le⟩
def r6372 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))))), .le⟩
def r6373 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))))) z)), .eq⟩
def r6374 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 8 z z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))))))), .le⟩
def r6375 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 16 z z) z) z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) z)), .le⟩
def r6376 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z)) z)), .le⟩
def r6377 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z))), .le⟩
def r6378 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z) z)) z)), .le⟩
def r6379 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) z)), .le⟩
def r6380 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z) z))), .eq⟩
def r6381 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z))), .eq⟩
def r6382 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 16 z z) z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)))), .le⟩
def r6383 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) z))), .le⟩
def r6384 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z) z)))), .le⟩
def r6385 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z)) z))), .le⟩
def r6386 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z)))), .le⟩
def r6387 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z) z) z)))), .le⟩
def r6388 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z)), .le⟩
def r6389 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-6) z z) z) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z)) z))), .le⟩
def r6390 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 16 z z) z) z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) z)), .le⟩
def r6391 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z) z) z)), .le⟩
def r6392 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))))), .le⟩
def r6393 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z) z) z)), .le⟩
def r6394 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z))) z)), .le⟩
def r6395 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z) z))) z)), .le⟩
def r6396 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))))), .le⟩
def r6397 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 16 z z) z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z))), .le⟩
def r6398 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z)))), .le⟩
def r6399 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)) z) z))), .le⟩
def r6400 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z)))), .le⟩
def r6401 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)))), .le⟩
def r6402 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z)))), .le⟩
def r6403 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z)), .le⟩
def r6404 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z)) z)))), .eq⟩
def r6405 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 16 z z) z) z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) z)), .le⟩
def r6406 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)))) z)), .le⟩
def r6407 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z))), .le⟩
def r6408 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)))) z)), .le⟩
def r6409 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)))) z)), .le⟩
def r6410 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) z))), .eq⟩
def r6411 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-6) z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z))), .le⟩
def r6412 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 16 z z) z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))))), .le⟩
def r6413 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z) z))), .le⟩
def r6414 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)))))), .le⟩
def r6415 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z) z))), .le⟩
def r6416 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)))))), .le⟩
def r6417 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z)))))), .eq⟩
def r6418 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z)))))), .le⟩
def r6419 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 16 z z) z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z)), .le⟩
def r6420 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) z) z)), .le⟩
def r6421 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)))), .le⟩
def r6422 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)) z) z)), .le⟩
def r6423 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z)) z)), .le⟩
def r6424 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z)))), .eq⟩
def r6425 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)))), .eq⟩
def r6426 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 16 z z) z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z))), .le⟩
def r6427 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z))))), .le⟩
def r6428 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z)) z))), .le⟩
def r6429 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z))))), .le⟩
def r6430 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z))))), .eq⟩
def r6431 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-3) z z) z) z) z)) z)) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z))))), .le⟩
def r6432 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z)), .le⟩
def r6433 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-6) z z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z))))), .le⟩
def r6434 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 16 z z) z) z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) z)), .le⟩
def r6435 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z)) z)), .le⟩
def r6436 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z))), .le⟩
def r6437 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z)) z)), .le⟩
def r6438 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z)) z)), .eq⟩
def r6439 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-3) z z) z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z)) z)), .le⟩
def r6440 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z))), .le⟩
def r6441 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z)) z)), .le⟩
def r6442 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 16 z z) z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)))), .le⟩
def r6443 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) z))), .le⟩
def r6444 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) z)))), .le⟩
def r6445 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)))) z))), .le⟩
def r6446 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z)))), .eq⟩
def r6447 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-3) z z) z) z) z))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)))) z))), .le⟩
def r6448 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z)), .le⟩
def r6449 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) z)))), .eq⟩
def r6450 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 16 z z) z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) z)), .le⟩
def r6451 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z) z)), .le⟩
def r6452 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))))), .le⟩
def r6453 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z) z)), .le⟩
def r6454 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))))) z)), .eq⟩
def r6455 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))))), .le⟩
def r6456 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-3) z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))))), .le⟩
def r6457 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-6) z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))))), .le⟩
def r6458 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 16 z z) z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z))), .le⟩
def r6459 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z)))), .le⟩
def r6460 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z) z) z))), .le⟩
def r6461 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z)))), .le⟩
def r6462 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z)))), .eq⟩
def r6463 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z) z)))), .le⟩
def r6464 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-3) z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z)))), .le⟩
def r6465 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z)))), .le⟩
def r6466 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 16 z z) z) z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z) z)), .le⟩
def r6467 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))) z)), .le⟩
def r6468 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z))), .le⟩
def r6469 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z))) z)), .le⟩
def r6470 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z))) z)), .eq⟩
def r6471 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z))), .le⟩
def r6472 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-3) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z))), .le⟩
def r6473 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z))), .eq⟩
def r6474 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 13 z z) z) z))) z) z) z))), .le⟩
def r6475 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-7) z z) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 20 z z) z) z))) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-13) z z) z) z))) z) z) z))), .le⟩
def r6476 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z))), .le⟩
def r6477 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 (n 1 z z) z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 0 (n 1 (n 1 z z) z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 0 (n 1 (n 1 z z) z) z)) (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 1 (n 1 z z) z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 (n 1 z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) (n 0 (n (-1) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))))), .le⟩
def r6478 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 (n 0 (n (-1) z z) z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))))), .le⟩
def r6479 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 (n 1 z z) (n 1 (n 1 z z) z))) (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 1 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 1 (n 0 (n 1 z z) z) z)) (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 (n 1 z z) (n 1 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 1 (n 1 z z) z)) (n 0 (n 1 z (n 1 z z)) (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n (-1) (n 0 (n 0 (n 0 (n 0 z (n 1 (n 0 (n 1 z z) z) z)) (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 (n 1 z z) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 1 (n 1 z z) z)) (n 0 (n 1 z (n 1 z z)) (n 0 z (n 1 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 (n 1 z z) (n 1 (n 1 z z) z))) (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 1 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z))))))) (n 0 (n (-8) z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))))), .le⟩
def r6480 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n (-1) (n (-1) z z) z))) (n 0 (n 0 (n 0 (n (-1) z z) (n (-1) z z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 0 z (n (-1) (n 0 (n (-1) z z) z) z)) (n 0 (n 0 (n (-1) z z) (n (-1) z z)) (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n (-1) (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) (n (-1) z z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n (-1) (n (-1) z z) z)) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n (-1) (n (-1) z z) z))) (n 0 (n 0 (n 0 (n (-1) z z) (n (-1) z z)) (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) (n 0 (n (-1) z z) z) z)) (n 0 (n 0 (n (-1) z z) (n (-1) z z)) (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n (-1) (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) (n (-1) z z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n (-1) (n (-1) z z) z)) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n (-1) (n (-1) z z) z))) (n 0 (n 0 (n 0 (n (-1) z z) (n (-1) z z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 0 z (n (-1) (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) (n (-1) z z)) (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n (-1) (n (-1) z z) z))))))) (n 0 (n 0 (n (-1) z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z) z)), .le⟩
def r6481 : Row := ⟨(n 64 (n 0 z (n (-1) z z)) z), .le⟩
def r6482 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) (n 0 (n (-20) z z) (n (-2) z z))) (n 0 (n (-3) (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n (-32) z z) z) z))) (n 0 (n 0 z (n (-1) (n (-1) (n (-8) z z) z) (n (-25) z z))) (n (-1) (n (-21) (n (-1) z z) (n (-1) z z)) (n 0 z (n (-1) z z))))) (n 0 (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) z) z) (n 0 (n (-35) z z) (n (-13) z z))) (n 0 (n (-11) z z) (n (-1) (n (-1) z z) z))) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) (n 0 (n 0 (n (-19) z z) z) (n (-1) z z))) (n 0 (n (-29) (n (-11) (n (-1) z z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n (-1) (n (-30) (n (-1) z z) z) (n (-9) z z))) (n (-1) (n (-9) (n (-1) z z) (n (-1) z z)) (n 0 (n 0 (n (-1) z z) z) (n (-1) z z)))) (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n (-13) z z) z) (n (-32) z z))) (n 0 (n (-26) (n (-4) z z) z) (n (-1) (n (-1) z z) z)))) (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) (n 0 z (n (-21) z z))) (n 0 (n (-18) (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n (-1) (n (-1) (n (-25) z z) z) z)) (n (-1) (n (-36) (n (-16) z z) (n (-1) z z)) (n 0 z (n (-1) z z))))))) (n 0 (n (-1) (n 0 (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) z) z) (n 0 (n (-27) z z) (n (-5) z z))) (n 0 (n (-6) z z) (n (-1) (n (-1) (n (-33) z z) z) z))) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) (n 0 (n 0 (n (-11) z z) z) (n (-29) z z))) (n 0 (n (-23) (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 0 z (n (-1) (n 0 (n (-1) z z) z) (n (-17) z z))) (n (-1) (n (-16) (n (-1) z z) (n (-1) z z)) (n 0 z (n (-1) z z)))) (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n (-21) z z) z) z)) (n 0 (n (-31) (n (-12) z z) z) (n (-1) (n (-1) z z) z))))) (n 0 (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) (n 0 (n (-32) z z) (n (-12) z z))) (n 0 (n (-9) (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n (-1) (n (-1) (n (-16) z z) z) (n (-33) z z))) (n (-1) (n (-29) (n (-8) z z) (n (-1) z z)) (n 0 z (n (-1) z z))))) (n 0 (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n (-1) z z) z) (n (-24) z z))) (n 0 (n (-20) z z) (n (-1) (n (-1) z z) z))) (n 0 (n (-1) (n (-3) (n (-1) z z) (n (-1) z z)) (n 0 (n 0 (n (-29) z z) z) (n (-1) z z))) (n 0 (n (-1) (n (-19) (n (-1) z z) z) z) z)))))) (n 1 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-24) z z) (n (-3) z z))) (n 0 (n (-6) z z) (n 0 (n 0 (n (-33) z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n (-9) z z) z) (n (-28) z z))) (n 0 (n (-24) z z) z))) (n 0 (n 0 (n 0 z (n 0 (n (-36) z z) (n (-16) z z))) (n 0 (n (-15) z z) z)) (n 0 (n 0 z (n 0 (n 0 (n (-20) z z) z) z)) (n 0 (n (-32) (n (-12) z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-31) z z) (n (-11) z z))) (n 0 (n (-10) z z) z)) (n 0 (n 0 z (n 0 (n 0 (n (-13) z z) z) (n (-33) z z))) (n 0 (n (-27) (n (-7) z z) z) z))) (n 0 (n 0 (n 0 z (n 0 z (n (-23) z z))) (n 0 (n (-17) z z) z)) (n 0 (n 0 z (n 0 (n 0 (n (-28) z z) z) z)) (n 0 (n (-35) (n (-18) z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-28) z z) (n (-8) z z))) (n 0 (n (-7) z z) z)) (n 0 (n 0 z (n 0 (n 0 (n (-12) z z) z) (n (-31) z z))) (n 0 (n (-26) z z) z))) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) (n (-20) z z))) (n 0 (n (-15) z z) z)) (n 0 (n 0 z (n 0 (n 0 (n (-21) z z) z) (n (-1) z z))) (n 0 (n (-35) (n (-15) z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-32) z z) (n (-13) z z))) (n 0 (n (-12) z z) (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n (-17) z z) z) z)) (n 0 (n (-30) (n (-10) z z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-5) z z) z) (n (-25) z z))) (n 0 (n (-20) z z) z)) (n 0 (n 0 (n (-4) z z) (n 0 (n 0 (n (-31) z z) z) z)) (n 0 (n 0 (n (-20) z z) z) z))))))), .eq⟩
def r6483 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 1 (n 0 (n 1 z z) (n 0 (n 3 z z) z)) (n 0 z (n 1 (n 21 z z) z))) (n 0 (n 1 (n 0 (n 1 z z) z) (n 0 (n 11 z z) z)) (n 0 (n 1 z z) (n 0 (n 29 z z) z)))) (n 0 (n 0 (n 0 z (n 1 (n 9 z z) z)) (n 1 (n 0 (n 1 z z) z) (n 0 (n 26 z z) z))) (n 1 (n 0 (n 1 z z) (n 0 (n 18 z z) z)) (n 0 z (n 1 (n 36 z z) z))))) (n 0 (n 0 (n 0 (n 1 (n 0 (n 1 z z) z) (n 0 (n 6 z z) z)) (n 0 (n 1 z z) (n 0 (n 23 z z) z))) (n 0 (n 0 z (n 1 (n 16 z z) (n 0 (n 0 (n 1 z z) z) z))) (n 1 (n 0 (n 1 z z) z) (n 0 (n 31 z z) z)))) (n 0 (n 1 (n 0 (n 1 z z) (n 0 (n 9 z z) z)) (n 0 z (n 1 (n 29 z z) z))) (n 0 (n 1 (n 0 (n 1 z z) z) (n 0 (n 20 z z) z)) (n 0 (n 1 (n 3 z z) z) (n 0 (n 1 z z) z)))))) (n (-1) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 6 z z) z)) (n 0 z (n 0 (n 24 z z) z))) (n 0 (n 0 z (n 0 (n 15 z z) (n 0 (n 0 (n 1 z z) z) z))) (n 0 z (n 0 (n 32 z z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 10 z z) z)) (n 0 z (n 0 (n 27 z z) z))) (n 0 (n 0 z (n 0 (n 17 z z) z)) (n 0 z (n 0 (n 35 z z) z))))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 7 z z) z)) (n 0 z (n 0 (n 26 z z) z))) (n 0 (n 0 z (n 0 (n 15 z z) (n 0 (n 0 (n 1 z z) z) z))) (n 0 z (n 0 (n 35 z z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 12 z z) z)) (n 0 z (n 0 (n 30 z z) z))) (n 0 (n 0 z (n 0 (n 20 z z) z)) (n 0 (n 0 (n 4 z z) z) z)))))), .le⟩
def r6484 : Row := ⟨(n 0 (n 0 (n (-1) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 1 (n (-1) z z) z) (n (-1) z z))) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 (n 0 (n 1 z z) z) (n 0 (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 (n 2 z z) (n (-1) z z))) (n 0 (n 1 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n 0 (n (-1) (n (-1) z z) z) z)) (n 0 (n 1 z (n (-1) z z)) (n 0 z (n (-1) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 1 z z) (n (-1) z z))) (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 (n 0 (n (-1) z z) z) (n (-1) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 (n (-1) z z) z) (n (-1) z z))) (n 0 (n 1 z (n (-1) z z)) (n 0 (n 0 (n (-1) z z) z) (n (-1) z z)))) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n (-1) z z))) (n 0 z (n 0 (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n 0 (n (-1) (n (-1) z z) z) z)) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z))) (n 0 (n 1 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n (-1) (n (-1) z z) z) z)) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 1 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 (n 0 (n 1 z z) z) (n 0 (n (-1) z z) z))))))) (n 0 (n 0 (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 z (n 1 (n 1 (n (-1) z z) z) z)) (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z))))) (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) z) (n 0 (n 1 z z) (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 (n 1 (n 1 z z) z) (n 1 z z))) (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 1 z z)))) (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n (-1) z z) z) (n (-1) z z))) (n 0 (n 0 (n 1 z z) z) (n 1 (n 1 z z) z)))) (n 1 (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 1 (n 1 z z) z)) (n 1 (n 0 (n 2 z z) (n 1 z z)) (n 0 z (n 1 z z))))))) (n 0 (n 0 (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 (n (-1) z z) z) z))) (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 1 (n 0 (n 1 z z) z) z)) (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n (-1) z z) z) (n (-1) z z))) (n 0 (n 1 (n 1 z z) z) (n 1 (n 1 z z) z))))) (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 z (n 1 (n 1 (n (-1) z z) z) (n (-1) z z))) (n 1 (n 0 (n 2 z z) (n 1 z z)) (n 0 z (n 1 z z))))) (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n (-1) z z) z) (n (-1) z z))) (n 0 (n 1 z z) (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 (n 1 (n 0 (n 1 z z) z) z) z))))))), .le⟩
def r6485 : Row := ⟨(n 0 (n 0 (n (-1) z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 0 (n 1 z z) z))) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 (n 0 (n 0 (n 1 (n 0 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 (n 1 (n 0 (n 1 z z) z) (n 0 (n 1 z z) (n 0 (n 0 (n 2 z z) z) z))) (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 1 (n 0 (n 1 z z) z) z)) (n 1 (n 0 (n 1 z z) z) (n 0 z (n 1 z z))))) (n 0 (n (-1) (n 0 (n 1 (n 0 (n 1 z z) z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) (n 1 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)))) (n 0 (n 1 (n 0 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 (n 1 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)) (n 0 (n 1 z z) (n 0 (n 1 z z) z))))))), .le⟩
def r6486 : Row := ⟨(n (-262144) (n 0 (n 0 (n 0 (n 0 (n 1 (n 0 (n 1 z z) z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) (n 1 (n 0 (n 1 z z) z) z))) (n 0 (n 1 (n 0 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 (n 1 (n 0 (n 1 z z) z) z) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 1 (n 0 (n 1 z z) z) z)) (n 1 (n 0 (n 1 z z) z) (n 0 z (n 1 z z)))) (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) (n 1 z z))))) (n 0 (n (-1) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 1 (n 0 (n 1 z z) z) z)) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 1 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 (n 0 (n 1 z z) z) z)) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 1 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 1 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z)))))))), .eq⟩
def r6487 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 (n (-2) z z) z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-1) (n (-2) z z) z))) (n 0 (n 0 (n 0 (n (-1) z z) (n (-2) z z)) (n 1 (n 1 z z) z)) (n 1 (n 0 (n 1 (n (-2) z z) z) (n 1 z z)) (n 0 z (n 1 z z))))) (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) (n (-1) (n 0 (n (-2) z z) z) z)) (n 0 (n 0 (n (-1) z z) (n (-2) z z)) (n 1 (n 1 z z) (n (-2) z z)))) (n 0 (n 1 (n 0 (n 1 (n (-2) z z) z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-1) (n (-2) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) (n (-2) z z)) (n 1 (n 0 (n 1 z z) z) z)) (n 1 (n 0 (n 1 (n (-2) z z) z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) (n (-1) (n (-2) z z) z)) (n 0 (n 0 z (n (-2) z z)) (n 1 (n 1 z z) (n (-2) z z))))) (n 1 (n 0 (n 1 (n 0 (n 1 (n (-2) z z) z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-1) (n (-2) z z) z))) (n 0 (n 0 (n 0 (n (-1) z z) (n (-2) z z)) (n 1 (n 1 z z) (n (-2) z z))) (n 1 (n 0 (n 0 (n (-2) z z) z) (n 1 z z)) (n 0 z (n 1 z z))))))) (n 0 (n 0 (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) (n (-1) (n 0 (n (-2) z z) z) z)) (n 0 (n 0 (n (-1) z z) (n (-2) z z)) (n 1 (n 1 z z) (n (-2) z z)))) (n 0 (n 1 (n 0 (n 1 (n (-2) z z) z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-1) (n (-2) z z) z)))) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) (n (-2) z z)) (n 1 (n 0 (n 1 z z) z) z)) (n 1 (n 0 (n 1 (n (-2) z z) z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) (n (-1) (n (-2) z z) z)) (n 0 (n 0 z (n (-2) z z)) (n 1 (n 1 z z) (n (-2) z z)))))) (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 (n (-2) z z) z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-1) (n (-2) z z) z))) (n 0 (n 0 (n 0 (n (-1) z z) (n (-2) z z)) (n 1 (n 1 z z) z)) (n 1 (n 0 (n 0 (n (-2) z z) z) (n 1 z z)) (n 0 z (n 1 z z))))) (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) (n (-1) (n (-2) z z) z)) (n 0 (n 0 (n (-1) z z) (n (-2) z z)) (n 1 (n 1 z z) (n (-2) z z)))) (n 0 (n 1 (n 0 (n 1 (n (-2) z z) z) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-1) (n (-2) z z) z))))))) (n 0 (n 0 (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 1 (n 1 z z) z)) (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z))))) (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 (n 0 (n 1 z z) z) z)) (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z)))) (n 1 (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))))))) (n (-2) (n 0 (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 1 (n 0 (n 1 z z) z) z)) (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z))))) (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))))) (n 0 (n 1 (n 0 (n 1 (n 0 (n 1 z z) z) z) z) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))))), .le⟩
def r6488 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 (n 7 z z) (n 1 z z))) (n 0 (n 1 z z) (n 0 (n 0 (n 11 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) (n 9 z z))) (n 0 (n 7 z z) z))) (n 0 (n 0 (n 0 z (n 0 (n 12 z z) (n 5 z z))) (n 0 (n 4 z z) z)) (n 0 (n 0 z (n 0 (n 0 (n 7 z z) z) z)) (n 0 (n 10 (n 3 z z) z) z)))) (n 1 (n 0 (n 0 (n 0 z (n 0 (n 10 z z) (n 3 z z))) (n 0 (n 3 z z) z)) (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) (n 11 z z))) (n 0 (n 9 (n 1 z z) z) z))) (n 0 (n 0 (n 0 z (n 0 z (n 7 z z))) (n 0 (n 6 z z) z)) (n 0 (n 0 z (n 0 (n 0 (n 9 z z) z) z)) (n 0 (n 12 (n 5 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 9 z z) (n 2 z z))) (n 0 (n 2 z z) (n 0 (n 0 (n 12 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) (n 10 z z))) (n 0 (n 8 z z) z))) (n 0 (n 0 (n 0 z (n 0 z (n 6 z z))) (n 0 (n 5 z z) z)) (n 0 (n 0 z (n 0 (n 0 (n 7 z z) z) (n 1 z z))) (n 0 (n 11 (n 4 z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 10 z z) (n 4 z z))) (n 0 (n 3 z z) (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 6 z z) z) (n 12 z z))) (n 0 (n 10 (n 2 z z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 8 z z))) (n 0 (n 7 z z) z)) (n 0 (n 0 (n 1 z z) (n 0 (n 0 (n 10 z z) z) z)) (n 0 (n 0 (n 6 z z) z) z)))))) (n 0 (n 0 (n (-1) (n 0 (n 0 (n 0 z (n 0 (n 8 (n (-1) z z) z) (n 1 z z))) (n (-1) (n 2 (n (-1) z z) (n (-1) z z)) (n 0 (n 0 (n 11 z z) z) (n (-1) z z)))) (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 3 z z) z) (n 10 z z))) (n 0 (n 8 z z) (n (-1) (n (-1) z z) z)))) (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) (n 0 (n 12 z z) (n 6 z z))) (n 0 (n 5 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n (-1) (n (-1) (n 7 z z) z) z)) (n (-1) (n 11 (n 3 z z) (n (-1) z z)) (n 0 z (n (-1) z z)))))) (n 0 (n 0 (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) z) z) (n 0 (n 10 z z) (n 4 z z))) (n 0 (n 3 z z) (n (-1) (n (-1) z z) z))) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) (n 0 (n 0 (n 5 z z) z) (n 11 z z))) (n 0 (n 9 (n 2 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 0 z (n (-1) (n 1 (n (-1) z z) z) (n 8 z z))) (n (-1) (n 6 (n (-1) z z) (n (-1) z z)) (n 0 z (n (-1) z z)))) (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 10 z z) z) z)) (n 0 (n 12 (n 6 z z) z) (n (-1) (n (-1) z z) z)))))) (n 0 (n 0 (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) (n 0 (n 9 z z) (n 3 z z))) (n 0 (n 2 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n (-1) (n (-1) (n 4 z z) z) (n 11 z z))) (n (-1) (n 9 (n (-1) z z) (n (-1) z z)) (n 0 z (n (-1) z z))))) (n 0 (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) z) z) (n 0 z (n 7 z z))) (n 0 (n 5 z z) (n (-1) (n (-1) z z) z))) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) (n 0 (n 0 (n 8 z z) z) z)) (n 0 (n 12 (n 5 (n (-1) z z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n (-1) (n 11 (n (-1) z z) z) (n 4 z z))) (n (-1) (n 4 (n (-1) z z) (n (-1) z z)) (n 0 z (n (-1) z z)))) (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 6 z z) z) z)) (n 0 (n 10 (n 3 z z) z) (n (-1) (n (-1) z z) z)))) (n (-1) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) (n 0 (n 0 (n 2 z z) z) (n 8 z z))) (n 0 (n 7 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 (n 1 z z) (n (-1) (n (-1) (n 11 z z) z) z)) (n (-1) (n 0 (n 6 z z) (n (-1) z z)) (n 0 z (n (-1) z z))))))))), .eq⟩
def r6489 : Row := ⟨(n (-3499) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z) z) z), .le⟩
def r6490 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r6491 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z)) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r6492 : Row := ⟨(n (-20999) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 3 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))) z)) z)) (n 0 z (n 0 (n 3 z z) z))), .le⟩
def r6493 : Row := ⟨(n (-59999) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 6 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z)) z))), .le⟩
def r6494 : Row := ⟨(n (-5396000) (n 20 z z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-24) z z) z) z))) z)) z) (n 0 (n 27 z z) z))), .le⟩
def r6495 : Row := ⟨(n (-8443654) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1250 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1079) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 855 z z) z) z))) z)) z) (n 0 (n 1249 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 285 z z) z) z))) z)) z))), .le⟩
def r6496 : Row := ⟨(n (-8218788) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1249 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1079) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 855 z z) z) z))) z)) z) (n 0 (n 1249 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 284 z z) z) z))) z)) z))), .le⟩
def r6497 : Row := ⟨(n (-8144175) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1249 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1079) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 855 z z) z) z))) z)) z) (n 0 (n 1249 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 284 z z) z) z))) z)) z))), .le⟩
def r6498 : Row := ⟨(n (-8113225) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1249 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1079) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 855 z z) z) z))) z)) z) (n 0 (n 1249 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 284 z z) z) z))) z)) z))), .le⟩
def r6499 : Row := ⟨(n (-72692046) (n 235 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1326 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-970) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 384 z z) z) z))) z)) z) (n 0 (n 1495 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 284 z z) z) z))) z)) z))), .le⟩
def r6500 : Row := ⟨(n (-201721429) (n 706 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1437 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-759) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-559) z z) z) z))) z)) z) (n 0 (n 1962 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 284 z z) z) z))) z)) z))), .le⟩
def r6501 : Row := ⟨(n (-356502766) (n 1272 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1497 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-520) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1690) z z) z) z))) z)) z) (n 0 (n 2478 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 284 z z) z) z))) z)) z))), .le⟩
def r6502 : Row := ⟨(n (-549979437) (n 1979 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1460 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-245) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3103) z z) z) z))) z)) z) (n 0 (n 3055 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 284 z z) z) z))) z)) z))), .le⟩
def r6503 : Row := ⟨(n 1 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z))), .le⟩
def r6504 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)))), .le⟩
def r6505 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))))), .le⟩
def r6506 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z))), .le⟩
def r6507 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z))), .le⟩
def r6508 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)) z)), .le⟩
def r6509 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z) z)), .le⟩
def r6510 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)) z)), .le⟩
def r6511 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)))), .le⟩
def r6512 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z)), .le⟩
def r6513 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z)), .le⟩
def r6514 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z)), .le⟩
def r6515 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z)))), .le⟩
def r6516 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)))), .le⟩
def r6517 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z))), .le⟩
def r6518 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)))), .le⟩
def r6519 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)))), .le⟩
def r6520 : Row := ⟨(n 1482349 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z))))) z))), .le⟩
def r6521 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z) z)), .le⟩
def r6522 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)) z), .le⟩
def r6523 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z))), .le⟩
def r6524 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-524288) z z) z) z)))))) z) z), .le⟩
def r6525 : Row := ⟨(n 10485745 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 10485760 z z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z) z) z) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1048576) z z) z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 8388608 z z) z)) z) (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1048576 z z) z) z)))))))), .le⟩
def r6526 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))))), .le⟩
def r6527 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))))), .le⟩
def r6528 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z) z)) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1048576) z z) z) z))))))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z)) z) z))), .le⟩
def r6529 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)))), .le⟩
def r6530 : Row := ⟨(n (-15) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z) z)) z))), .le⟩
def r6531 : Row := ⟨(n (-15) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) z) z) z))), .le⟩
def r6532 : Row := ⟨(n (-15) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) z) z) z))), .le⟩
def r6533 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z) z))))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z) z) z) z)))), .le⟩
def r6534 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) z))), .le⟩
def r6535 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) z)), .le⟩
def r6536 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) z))), .le⟩
def r6537 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) z))), .le⟩
def r6538 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) z)), .le⟩
def r6539 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))), .le⟩
def r6540 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))))), .le⟩
def r6541 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) z), .le⟩
def r6542 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))), .le⟩
def r6543 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))), .le⟩
def r6544 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) z)), .le⟩
def r6545 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) z)), .le⟩
def r6546 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z)) z)), .le⟩
def r6547 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) z))), .le⟩
def r6548 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))))), .le⟩
def r6549 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) z)), .le⟩
def r6550 : Row := ⟨(n 5242874 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z)) z) z) z))), .le⟩
def r6551 : Row := ⟨(n (-28) z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z)) z) z) z))), .le⟩
def r6552 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z)) z)), .le⟩
def r6553 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))))), .le⟩
def r6554 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z)) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z)) z) z))), .le⟩
def r6555 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z)), .le⟩
def r6556 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z)) z)), .le⟩
def r6557 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z) z)) z)) z)), .le⟩
def r6558 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))), .le⟩
def r6559 : Row := ⟨(n 1572849 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-524288) z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1048576 z z) z) z)))))))), .le⟩
def r6560 : Row := ⟨(n 2621425 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1048576 z z) z) z))))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-524288) z z) z)) z)) z) z) z))), .le⟩
def r6561 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))))), .le⟩
def r6562 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))))), .le⟩
def r6563 : Row := ⟨(n 1572849 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5242880 z z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z) (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z) z) z))), .le⟩
def r6564 : Row := ⟨(n 262129 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 524288 z z) z) z)))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1048576 z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) (n 0 (n 0 z (n 0 (n (-262144) z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-524288) z z) z) z)))))))), .le⟩
def r6565 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2621440 z z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-524288) z z) z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1048576 z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-524288) z z) z) z)))))))), .le⟩
def r6566 : Row := ⟨(n 1048574 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 6291456 z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z))))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z)) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 10485760 z z) z) z))))) z))), .le⟩
def r6567 : Row := ⟨(n 524273 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 4194304 z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z))))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-524288) z z) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 6291456 z z) z) z))))) z))), .le⟩
def r6568 : Row := ⟨(n 5242874 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z)) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4194304 z z) z) z)))) z)))), .le⟩
def r6569 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1048576) z z) z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z) z)))))), .le⟩
def r6570 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z)))), .le⟩
def r6571 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z) z)) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1048576) z z) z) z)))))))), .le⟩
def r6572 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)))), .le⟩
def r6573 : Row := ⟨(n (-15) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1048576 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1048576 z z) z) z)))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1048576 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1048576) z z) z) z)))))))), .le⟩
def r6574 : Row := ⟨(n (-15) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 3145728 z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z) z)))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) (n 0 z (n 0 (n 0 (n 1048576 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1048576) z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))) z)))), .le⟩
def r6575 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z)) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 4194304 z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1048576) z z) z) z)))))))), .le⟩
def r6576 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1048576 z z) z) z)))) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 4194304 z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))) z)))), .le⟩
def r6577 : Row := ⟨(n 10485745 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z) (n 0 z (n 0 (n 0 (n 4194304 z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8388608) z z) z)) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 35651584 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1048576) z z) z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 10485760 z z) z)) z)) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-3145728) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 16777216 z z) z) z)))) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 18874368 z z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 20971520 z z) z)) z) z)))))), .le⟩
def r6578 : Row := ⟨(n 10485745 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z) (n 0 z (n 0 (n 0 (n 4194304 z z) z) z)))) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 35651584 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1048576) z z) z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-3145728) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 16777216 z z) z) z)))) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 18874368 z z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 12582912 z z) z)) z) z)))))), .le⟩
def r6579 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-10485760) z z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z) (n 0 z (n 0 (n 0 (n 4194304 z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8388608) z z) z)) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 35651584 z z) z) z)))) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 10485760 z z) z)) z)) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-3145728) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 16777216 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8388608) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 18874368 z z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 20971520 z z) z)) z) (n 0 z (n 0 (n 0 (n (-1048576) z z) z) z)))))))), .le⟩
def r6580 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-10485760) z z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z) (n 0 z (n 0 (n 0 (n 4194304 z z) z) z)))) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 35651584 z z) z) z)))) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-3145728) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 16777216 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8388608) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 18874368 z z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 12582912 z z) z)) z) (n 0 z (n 0 (n 0 (n (-1048576) z z) z) z)))))))), .le⟩
def r6581 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))))), .le⟩
def r6582 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))), .le⟩
def r6583 : Row := ⟨(n (-1) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) z))), .le⟩
def r6584 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z)))) z) z))), .eq⟩
def r6585 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z)))) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)))) z), .eq⟩
def r6586 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z)))) z))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))))), .eq⟩
def r6587 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)))), .eq⟩
def r6588 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z))), .eq⟩
def r6589 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z)) z) z) z))), .eq⟩
def r6590 : Row := ⟨(n (-1482999) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z))))) z))), .le⟩
def r6591 : Row := ⟨(n 1048574 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 6291456 z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 10485760 z z) z) z))))) z))), .le⟩
def r6592 : Row := ⟨(n (-1069545) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-6291456) z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-10485760) z z) z) z))))) z))), .le⟩
def r6593 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z))))))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) z) z)), .le⟩
def r6594 : Row := ⟨(n 57671610 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-10) z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 8388608 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-19) z z) z) z))) z))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 31457280 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-10485760) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 71303168 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-10) z z) z) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 15 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 10485760 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-6291456) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 33554432 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-14) z z) z) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 8388608 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 52428800 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-10485760) z z) z)) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-10) z z) z) z))) z))))), .le⟩
def r6595 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z))))))) (n 1 z z)), .eq⟩
def r6596 : Row := ⟨(n 2097152 (n 0 (n 1 z z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z)))))))), .eq⟩
def r6597 : Row := ⟨(n 2097152 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z) z) z) z) (n 2 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1048576) z z) z) z)))))) z) (n 1 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z) z) z) z) z))), .eq⟩
def r6598 : Row := ⟨(n 1048576 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-5242880) z z) z) z)))))) z) (n 0 (n 4 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z)))))) (n 1 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z) z) z) z) z))), .eq⟩
def r6599 : Row := ⟨(n (-5242874) (n (-1) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) z) z), .eq⟩
def r6600 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) z)), .eq⟩
def r6601 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)))) (n 0 z (n 0 (n (-1) z z) z))), .eq⟩
def r6602 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))))), .eq⟩
def r6603 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)) z), .eq⟩
def r6604 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z))), .eq⟩
def r6605 : Row := ⟨(n 11009985 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z))) z) (n 0 z (n 0 (n (-3) z z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))) z))))), .le⟩
def r6606 : Row := ⟨(n (-5518542) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z))))), .le⟩
def r6607 : Row := ⟨(n (-318677137914) (n 1206632 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1367804 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-98975) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1447522) z z) z) z))) z)) z) (n 0 (n 1430426 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-100585) z z) z) z))) z)) z))), .le⟩
def r6608 : Row := ⟨(n (-317864298651) (n 1199777 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1367804 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-99229) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1452164) z z) z) z))) z)) z) (n 0 (n 1430426 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-100585) z z) z) z))) z)) z))), .le⟩
def r6609 : Row := ⟨(n (-317196669767) (n 1192923 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1367803 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-99484) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1456806) z z) z) z))) z)) z) (n 0 (n 1430426 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-100585) z z) z) z))) z)) z))), .le⟩
def r6610 : Row := ⟨(n (-316674251295) (n 1186068 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1367804 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-99739) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1461449) z z) z) z))) z)) z) (n 0 (n 1430425 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-100585) z z) z) z))) z)) z))), .le⟩
def r6611 : Row := ⟨(n 1048575 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z) z) z) z) z) z)), .lt⟩
def r6612 : Row := ⟨(n 1048575 (n 0 (n 0 (n 1 z z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z) z) z) z) z) z)), .eq⟩
def r6613 : Row := ⟨(n (-1048575) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2097152) z z) z) z)))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z) z) z) z) z) z)), .le⟩
end RowTable
namespace j4_W
open RowTable
def rows : Array Row := #[
  r123,r1214,r1058,r1294,r4,r1849,r37,r188,r100,r8,r1291,r1180,r405,r45,r374,r432,r16,r139,r460,r116,r63,r19,r98,r1174,r1134,r265,r323,r454,r1285,r76,r1839,r66,
  r302,r462,r203,r130,r85,r293,r51,r147,r1286,r1841,r1249,r283,r129,r308,r242,r304,r194,r1075,r335,r1060,r41,r70,r1076,r101,r1842,r156,r371,r119,r104,r1095,r1135,r1102,
  r468,r322,r177,r395,r1094,r1054,r481,r1173,r319,r435,r114,r151,r131,r219,r115,r1074,r24,r233,r1265,r455,r1059,r1209,r1049,r1191,r1837,r150,r1219,r214,r380,r1046,r1109,r458,
  r353,r208,r1129,r1846,r53,r1044,r471,r273,r27,r50,r1250,r10,r318,r1255,r44,r33,r404,r365,r165,r1166,r420,r1283,r54,r373,r88,r421,r1207,r186,r419,r1104,r1215,r121,
  r262,r1078,r441,r478,r356,r244,r11,r479,r442,r1165,r289,r200,r246,r1267,r218,r1056,r295,r1251,r60,r250,r113,r271,r81,r15,r192,r212,r386,r266,r1292,r378,r29,r142,
  r443,r205,r1168,r451,r83,r264,r364,r337,r216,r1237,r394,r80,r274,r288,r1144,r235,r211,r440,r148,r141,r32,r125,r1218,r1045,r306,r251,r392,r182,r413,r355,r1284,r234,
  r402,r400,r379,r255,r418,r57,r87,r298,r55,r332,r184,r95,r357,r447,r312,r1084,r433,r109,r1089,r209,r1138,r1145,r299,r280,r1,r149,r449,r159,r1289,r1844,r1163,r272,
  r1261,r134,r96,r431,r450,r112,r444,r366,r1281,r111,r1072,r65,r61,r1177,r372,r82,r1063,r399,r145,r1297,r1161,r303,r1088,r359,r408,r1057,r103,r241,r105,r58,r201,r124,
  r155,r256,r1256,r409,r1299,r158,r1834,r1105,r172,r1282,r1092,r300,r439,r465,r1048,r202,r13,r1203,r1171,r0,r140,r360,r396,r261,r14,r127,r403,r163,r1047,r221,r1170,r79,
  r117,r94,r179,r367,r102,r1210,r46,r362,r198,r1127,r1172,r412,r416,r389,r259,r1050,r340,r1061,r167,r89,r1139,r236,r204,r406,r1266,r237,r1069,r136,r126,r9,r1835,r341,
  r437,r423,r36,r1832,r475,r281,r1288,r160,r178,r269,r97,r301,r1167,r446,r382,r1077,r1252,r448,r93,r252,r1293,r452,r424,r174,r286,r223,r1085,r217,r122,r473,r1211,r287,
  r162,r128,r1205,r231,r407,r153,r1838,r1300,r110,r336,r1169,r191,r358,r328,r133,r35,r1253,r1068,r387,r230,r257,r232,r430,r401,r157,r1221,r445,r118,r347,r1220,r411,r62,
  r331,r268,r154,r1115,r1071,r143,r73,r249,r107,r106,r1836,r361,r23,r310,r26,r397,r173,r1257,r1848,r1103,r67,r1178,r321,r253,r222,r456,r453,r1098,r414,r43,r434,r1290,
  r276,r463,r1051,r482,r370,r146,r238,r175,r330,r190,r1142,r169,r1248,r1264,r1213,r307,r1206,r28,r189,r1843,r349,r228,r1090,r339,r161,r1099,r1840,r278,r329,r47,r226,r91,
  r313,r1287,r7,r22,r197,r1208,r1096,r2,r187,r1216,r436,r263,r108,r25,r474,r56,r144,r270,r64,r429,r398,r422,r170,r1052,r84,r1847,r344,r438,r377,r1260,r410,r464,
  r210,r254,r40,r248,r34,r320,r1845,r138,r74,r296,r334,r1212,r135,r428,r383,r39,r469,r239,r1204,r1062,r327,r1143,r52,r68,r120,r425,r224,r345,r1079,r483,r426,r385,
  r384,r375,r166,r86,r92,r461,r466,r338,r180,r31,r393,r225,r348,r415,r195,r59,r315,r1179,r207,r18,r277,r1055,r183,r352,r1128,r243,r1066,r215,r1093,r1065,r69,r20,
  r30,r42,r1258,r1298,r342,r354,r1162,r1295,r427,r457,r311,r3,r368,r325,r417,r477,r351,r333,r291,r1202,r459,r1073,r1080,r1164,r227,r1082,r181,r258,r206,r132,r467,r1083,
  r1136,r213,r470,r363,r1254,r267,r6,r350,r1259,r1137,r1067,r1833,r137,r5908,r485,r486,r487,r5909,r5910,r5911,r5912,r5913,r490,r491,r492,r5914,r5915,r5916,r5917,r5918,r5919,r495,
  r496,r497,r5920,r5921,r5922,r5923,r5924,r5925,r5926,r5927,r5928,r5929,r5930,r5931,r5932,r5933,r5934,r5935,r5936,r5937,r5938,r5939,r5940,r5941,r5942,r5943,r5944,r5945,r5946,r5947,r5948,r5949,
  r5950,r5951,r5952,r5953,r5954,r5955,r5956,r5957,r5958,r5959,r5960,r5961,r5962,r5963,r5964,r5965,r5966,r5967,r5968,r5969,r5970,r502,r5971,r5972,r5973,r5974,r5975,r5976,r5977,r5978,r5979,r506,
  r5980,r5981,r5982,r5983,r5984,r5985,r5986,r513,r5987,r5988,r5989,r5990,r5991,r5992,r5993,r520,r5994,r5995,r5996,r5997,r5998,r5999,r6000,r6001,r527,r6002,r6003,r6004,r6005,r6006,r6007,r6008,
  r6009,r6010,r533,r6011,r6012,r6013,r6014,r6015,r6016,r6017,r539,r6018,r6019,r6020,r6021,r6022,r6023,r6024,r545,r6025,r6026,r6027,r6028,r6029,r6030,r552,r6031,r6032,r6033,r6034,r6035,r6036,
  r6037,r559,r6038,r6039,r6040,r6041,r6042,r566,r6043,r6044,r6045,r6046,r572,r6047,r6048,r6049,r6050,r6051,r6052,r6053,r578,r6054,r6055,r6056,r6057,r6058,r6059,r6060,r6061,r584,r6062,r6063,
  r6064,r6065,r6065,r6066,r591,r6067,r6068,r6069,r6070,r6071,r6072,r6073,r6074,r6075,r6076,r6077,r6078,r6079,r6080,r6081,r6082,r6083,r6084,r6085,r6086,r6087,r6088,r6089,r6090,r6091,r6092,r6093,
  r6094,r6095,r6096,r6097,r6098,r6099,r6100,r6101,r6102,r6103,r6104,r6105,r6106,r6107,r6108,r6109,r6110,r6111,r6112,r6113,r6114,r6115,r6116,r6117,r6118,r6119,r6120,r6121,r6122,r6123,r6124,r6125,
  r6126,r6127,r6128,r6129,r6130,r6131,r6132,r6133,r6134,r6135,r6136,r6137,r6136,r6138,r6139,r6140,r6141,r6142,r6143,r6144,r6145,r6146,r6147,r6148,r6149,r6150,r6151,r6152,r6153,r6154,r6155,r6156,
  r6157,r6158,r6159,r6160,r6161,r6162,r6163,r6164,r6165,r6166,r6167,r6168,r6169,r6170,r6171,r6172,r6173,r6174,r6175,r6176,r6177,r6178,r6179,r6180,r6181,r6182,r6183,r6184,r6185,r6186,r6187,r6188,
  r6189,r6190,r6191,r6192,r6193,r6194,r6195,r6196,r6197,r6198,r6199,r6200,r6201,r6202,r6203,r6204,r6205,r6206,r6207,r6208,r6209,r6210,r6211,r6212,r6213,r6214,r6215,r6216,r6217,r6218,r3180,r6219,
  r6220,r6221,r3188,r6222,r6223,r6224,r6225,r6226,r6227,r6228,r3197,r6229,r6230,r6231,r6232,r6233,r6234,r6235,r3205,r6236,r6237,r6238,r6239,r6240,r6241,r6242,r3212,r6243,r6244,r6245,r6246,r6247,
  r6248,r3220,r6249,r6250,r6251,r6252,r6253,r6254,r3228,r6255,r6256,r6257,r6258,r6259,r6260,r3235,r6261,r6262,r3238,r6263,r6264,r6265,r6266,r3243,r6267,r6268,r3246,r6269,r6270,r6269,r6271,r3251,
  r6272,r6273,r3254,r6274,r6275,r6276,r6277,r3258,r6278,r6279,r3261,r6280,r6281,r6282,r3266,r6283,r6284,r6285,r6286,r6287,r6288,r3275,r6289,r6290,r6291,r6292,r6293,r6294,r3283,r6295,r6296,r3286,
  r6297,r6298,r6299,r6300,r3292,r6301,r6302,r3295,r6303,r6304,r6305,r6306,r3301,r6307,r6308,r3304,r6309,r6310,r6311,r6312,r3309,r6313,r6314,r3312,r6315,r6316,r6317,r6318,r3318,r6319,r6320,r3321,
  r6321,r6322,r6323,r6324,r3327,r6325,r6326,r3330,r6327,r6328,r6329,r6330,r6331,r6332,r6333,r6334,r6335,r6336,r6337,r6338,r6339,r6340,r6341,r6342,r6343,r6344,r6345,r6346,r6347,r6348,r6349,r6350,
  r6351,r6352,r6353,r6354,r6355,r6356,r6357,r6358,r6359,r6360,r6361,r6362,r6363,r6364,r6365,r6366,r6367,r6368,r6369,r6370,r6371,r6372,r6373,r6374,r6375,r6376,r6377,r6378,r6379,r6380,r6381,r6382,
  r6383,r6384,r6385,r6386,r6387,r6388,r6389,r6390,r6391,r6392,r6393,r6394,r6395,r6396,r6395,r6397,r6398,r6399,r6400,r6401,r6402,r6403,r6404,r6405,r6406,r6407,r6408,r6409,r6410,r6411,r6412,r6413,
  r6414,r6415,r6416,r6417,r6418,r6419,r6420,r6421,r6422,r6423,r6424,r6425,r6426,r6427,r6428,r6429,r6430,r6431,r6432,r6433,r6434,r6435,r6436,r6437,r6438,r6439,r6440,r6441,r6442,r6443,r6444,r6445,
  r6446,r6447,r6448,r6449,r6450,r6451,r6452,r6453,r6454,r6455,r6456,r6457,r6458,r6459,r6460,r6461,r6462,r6463,r6464,r6465,r6466,r6467,r6468,r6469,r6470,r6471,r6472,r6473,r6474,r6475,r6476,r6477,
  r6478,r6479,r6480,r886,r887,r6481,r889,r6482,r6483,r6484,r6485,r6486,r6487,r6488,r898,r899,r6489,r6490,r6491,r6492,r6493,r905,r906,r907,r6494,r6495,r6496,r6497,r6498,r6499,r6500,r6501,
  r6502,r6503,r6504,r6505,r6506,r6507,r6508,r6509,r6510,r6511,r6512,r6513,r6514,r6515,r6516,r6517,r6518,r6519,r6520,r6521,r6522,r6523,r6524,r6525,r6526,r6527,r6528,r6529,r6530,r6531,r6532,r6533,
  r6534,r6535,r6536,r6537,r6538,r6539,r6540,r6541,r6542,r6543,r6544,r6545,r6546,r6547,r6548,r6549,r6550,r6551,r6552,r6553,r6554,r6555,r6556,r6557,r6558,r6559,r6560,r6561,r6562,r6563,r6564,r6565,
  r6566,r6567,r6568,r6569,r6570,r6571,r6572,r6573,r6574,r6575,r6576,r6577,r6578,r6579,r6580,r6581,r6582,r6583,r6584,r6585,r6586,r6587,r6588,r6589,r6590,r6591,r6592,r6593,r6594,r6595,r6596,r6597,
  r6598,r6599,r6600,r6601,r6602,r6603,r6604,r6605,r6606,r6607,r6608,r6609,r6610,r1025,r1026,r1027,r1028,r6611,r6612,r6613,r1032,r1033,r1034,r1035,r1036,r1037,r1038,r1039,r1040,r1041,r1042
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0_0 (i : ℕ) : Bool := (i < 1359) || [1359,1360,1361,1362].contains i
def active0_1 (i : ℕ) : Bool := (i < 1359) || [1359,1360,1363].contains i
def active1_0 (i : ℕ) : Bool := (i < 1359) || [1361,1362,1364,1365,1366,1367].contains i
def active1_1 (i : ℕ) : Bool := (i < 1359) || [1359,1363,1364,1365,1366,1367].contains i
def active2_0 (i : ℕ) : Bool := (i < 1359) || [1361,1362,1366,1367,1368,1369,1370].contains i
def active2_1 (i : ℕ) : Bool := (i < 1359) || [1359,1363,1366,1367,1368,1369,1370].contains i
def active3_0 (i : ℕ) : Bool := (i < 1359) || [1361,1362,1364,1365,1371,1372].contains i
def active3_1 (i : ℕ) : Bool := (i < 1359) || [1359,1363,1364,1365,1371,1372].contains i
def active4_0 (i : ℕ) : Bool := (i < 1359) || [1361,1362,1368,1369,1370,1371,1372].contains i
def active4_1 (i : ℕ) : Bool := (i < 1359) || [1359,1363,1368,1369,1370,1371,1372].contains i
def active5_0 (i : ℕ) : Bool := (i < 1359) || [1361,1362,1364,1365,1373,1374].contains i
def active5_1 (i : ℕ) : Bool := (i < 1359) || [1359,1363,1364,1365,1373,1374].contains i
def active6_0 (i : ℕ) : Bool := (i < 1359) || [1361,1362,1368,1369,1370,1373,1374].contains i
def active6_1 (i : ℕ) : Bool := (i < 1359) || [1359,1363,1368,1369,1370,1373,1374].contains i
def active (branch : Fin 14) : ℕ → Bool := ![active0_0, active0_1, active1_0, active1_1, active2_0, active2_1, active3_0, active3_1, active4_0, active4_1, active5_0, active5_1, active6_0, active6_1] branch
def Satisfies (branch : Fin 14) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 1359
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 2898565337830783000698437770560
def mw1 : ℤ := 1635229489034956188998357435520
def mw2 : ℤ := 2898124894937308706825552255040
def mw3 : ℤ := 2323052106371432893101490809600
def mw4 : ℤ := 286081867146827234757622508160
def mw5 : ℤ := 504367496327978282807456026560
def mw6 : ℤ := 66236928044424452754589463040
def mw7 : ℤ := 789330496447028077484764523520
def mw8 : ℤ := 4676615538992415660139163702400
def mw9 : ℤ := 677550352433834301841964737920
def mw10 : ℤ := 2592908625636078076154750133120
def mw11 : ℤ := 1991942057284495792000564428480
def mw12 : ℤ := 16028746270544301285705080640
def mw13 : ℤ := 517131460341686952422085865440
def mw14 : ℤ := 3066913977984876810370065944640
def mw15 : ℤ := 132473856088848905509178926080
def mw16 : ℤ := 111549266690001605467496894400
def mw17 : ℤ := 249623465253220802998907023488
def mw18 : ℤ := 1794371451931909920294830317440
def mw19 : ℤ := 2305292645275866714477482788770
def mw20 : ℤ := 116439425993152686834393132240
def mw21 : ℤ := 312561720137559983325054106560
def mw22 : ℤ := 957679136601121887156392697600
def mw23 : ℤ := 1288863776823244150929340012800
def mw24 : ℤ := 1067782756052058673218531488640
def mw25 : ℤ := 500371542657344568234905986560
def mw26 : ℤ := 1297860888510102105606912680640
def mw27 : ℤ := 2526671697591653623400160670080
def mw28 : ℤ := 3321514834124747056455234226560
def mw29 : ℤ := 1568992560990531736243767972480
def mw30 : ℤ := 1566062194965400345557231276480
def mw31 : ℤ := 2338307769496207830069581851200
def mw32 : ℤ := 4141885898685257828739567460800
def mw33 : ℤ := 1878623915102960328882285383040
def mw34 : ℤ := 1882484894338497082429273732800
def mw35 : ℤ := 1212279992740992133241560979520
def mw36 : ℤ := 805211304323831044465983393600
def mw37 : ℤ := 985299168372542122281858574080
def mw38 : ℤ := 303692478968162307513803040
def mw39 : ℤ := 1823593417130401982328936254400
def mw40 : ℤ := 514829791027401932828297042400
def mw41 : ℤ := 3295986906097329717225974548800
def mw42 : ℤ := 2761257265790171885826378307200
def mw43 : ℤ := 376496978867699416485854746560
def mw44 : ℤ := 78106686425615755574873104080
def mw45 : ℤ := 2332675805793588828855786948990
def mw46 : ℤ := 1281674612174921805778369985280
def mw47 : ℤ := 1043231616699685130884784042880
def mw48 : ℤ := 297741502342154203838788685220
def mw49 : ℤ := 2643964481690912754613269488640
def mw50 : ℤ := 513336192344289508848068338560
def mw51 : ℤ := 263732942261825161788302640000
def mw52 : ℤ := 2221014985396948698856473032640
def mw53 : ℤ := 2463247920931355305704646435200
def mw54 : ℤ := 1396495232936615545575927845760
def mw55 : ℤ := 272939619518965240163457932160
def mw56 : ℤ := 1253781412570628526998375063010
def mw57 : ℤ := 560257568334575170628855919360
def mw58 : ℤ := 3718936402391293772982771004800
def mw59 : ℤ := 757039638829489322658940155840
def mw60 : ℤ := 190550158748134727836716196320
def mw61 : ℤ := 1915358273202243774312785395200
def mw62 : ℤ := 1389835310152226021288344445760
def mw63 : ℤ := 224448277730972821190610691200
def mw64 : ℤ := 7991907341267429145100080000
def mw65 : ℤ := 1380628632895085942913189153600
def mw66 : ℤ := 492649584186271061140929287040
def mw67 : ℤ := 2375134478524768143570203019840
def mw68 : ℤ := 2955897505117626366845575722240
def mw69 : ℤ := 1262061028576181583592698745890
def mw70 : ℤ := 1141208848744805471124090979200
def mw71 : ℤ := 1686285345089790867456876791040
def mw72 : ℤ := 404536141779683899006485871680
def mw73 : ℤ := 502976904450597750136208612640
def mw74 : ℤ := 3015858121930042131911546589120
def mw75 : ℤ := 231556080322612540986534074850
def mw76 : ℤ := 1970598336745084244563717148160
def mw77 : ℤ := 81485606116326313465711165200
def mw78 : ℤ := 1492408776908279718555988939200
def mw79 : ℤ := 534729640307157831399596241600
def mw80 : ℤ := 2282922575136024204768549843315
def mw81 : ℤ := 3438807618224006187668343045120
def mw82 : ℤ := 1579339417028359301176957542720
def mw83 : ℤ := 4396486754825128074824735742720
def mw84 : ℤ := 3601643618292034641769662186240
def mw85 : ℤ := 3389584868408362729721255130816
def mw86 : ℤ := 2873037409803365661469178092800
def mw87 : ℤ := 1798065489102984643099676576640
def mw88 : ℤ := 1477948752558813183422787861120
def mw89 : ℤ := 1385974330916689267741356096000
def mw90 : ℤ := 374962532658176070089995531200
def mw91 : ℤ := 2058178985328920244755153891520
def mw92 : ℤ := 580763026592858223275372702400
def mw93 : ℤ := 2246542913424366038085732710400
def mw94 : ℤ := 1517936704935697057785248616960
def mw95 : ℤ := 3184206762084135941583174763200
def mw96 : ℤ := 897185725965954960147415158720
def mw97 : ℤ := 508970834956548321995033672640
def mw98 : ℤ := 1784877066010484214470451422400
def mw99 : ℤ := 1073412610779129284416301989440
def mw100 : ℤ := 254600856139870246085168281920
def mw101 : ℤ := 2481128481622884300511950347520
def mw102 : ℤ := 1263335848795826811700080335040
def mw103 : ℤ := 2363835697523625169298841528960
def mw104 : ℤ := 3973537258531164019067939286720
def mw105 : ℤ := 514964765462498893853858732640
def mw106 : ℤ := 717097861917243882331539978240
def mw107 : ℤ := 463278436717408673762781481920
def mw108 : ℤ := 316119006894128574564528653280
def mw109 : ℤ := 1940886201229661113542045072960
def mw110 : ℤ := 1029659582054803865656594084800
def mw111 : ℤ := 297198242874554410086790136408
def mw112 : ℤ := 983207064628539226385652375360
def mw113 : ℤ := 9989884176584286431375100000
def mw114 : ℤ := 632845398746193473744084912640
def mw115 : ℤ := 507436388747024975599174457280
def mw116 : ℤ := 889513494918338228168119081920
def mw117 : ℤ := 62400812520616086764941424640
def mw118 : ℤ := 458717721594658727530644369600
def mw119 : ℤ := 146156001457098744205590263040
def mw120 : ℤ := -79919073412674291451000800000
def mw121 : ℤ := 216953644624273143192316838400
def mw122 : ℤ := 761154583120537463398761685920
def mw123 : ℤ := 764711869877106054638236232640
def mw124 : ℤ := 158059503447064287282264326640
def mw125 : ℤ := 224296431491488740036853789680
def mw126 : ℤ := -257414895513700966414148521200
def mw127 : ℤ := -337333968926375257865149321200
def mw128 : ℤ := -66236928044424452754589463040
def mw129 : ℤ := 194874668609464992274120350720
def mw130 : ℤ := 506669165642263302401244849600
def mw131 : ℤ := 2301669314285019593788823040
def mw132 : ℤ := -646048029673967266691790244800
def mw133 : ℤ := 63935258730139433160800640000
def mw134 : ℤ := 14129692179360814728536941440
def mw135 : ℤ := -702311057356489967873294808000
def mw136 : ℤ := 31200406260308043382470712320
def mw137 : ℤ := 97437334304732496137060175360
def mw138 : ℤ := 2044441412882365595258160000
def mw139 : ℤ := -1095081707267039564704855204800
def mw140 : ℤ := 32711062606117849524130560000
def mw141 : ℤ := -47208010806556441926870240000
def mw142 : ℤ := 3219135305424983123765040000
def mw143 : ℤ := 468188691103283581354231089600
def mw144 : ℤ := 117743092931224182734830103040
def mw145 : ℤ := -1056904155759404495028381604800
def mw146 : ℤ := 51506164886799729980240640000
def mw147 : ℤ := 37883878034499415294346880000
def mw148 : ℤ := 10597269134520611046402706080
def mw149 : ℤ := -500371542657344568234905986560
def mw150 : ℤ := 132170163609880743201665123040
def mw151 : ℤ := 8133548529838814966256315264
def mw152 : ℤ := 4497107737141499821710469632
def mw153 : ℤ := 504438316922263975718034144192
def mw154 : ℤ := -504438316922263975718034144192
def mw155 : ℤ := 130136776477421039460101044224
def mw156 : ℤ := 694917655076113010644172222880
def mw157 : ℤ := 158211349686548368436021228160
def mw158 : ℤ := 290381513296429111637686351200
def mw159 : ℤ := 8279616005553056594323682880
def mw160 : ℤ := 382355934938553027319118116320
def mw161 : ℤ := 448592862982977480073707579360
def mw162 : ℤ := 62072256329919536900087310240
def mw163 : ℤ := 316422699373096736872042456320
def mw164 : ℤ := -158211349686548368436021228160
def mw165 : ℤ := 32176861939212620801768565150
def mw166 : ℤ := -191177967469276513659559058160
def mw167 : ℤ := 257414895513700966414148521200
def mw168 : ℤ := 72595378324107277909421587800
def mw169 : ℤ := 274863449213949227412664523640
def mw170 : ℤ := -723456312196926707486372103000
def mw171 : ℤ := 37169728740281742508753012800
def mw172 : ℤ := 161068824541220884204596388800
def mw173 : ℤ := 36172815609846335374318605150
def mw174 : ℤ := 690314316447542971456594576800
def mw175 : ℤ := 450894532297262499667496402400
def mw176 : ℤ := 636841352416827188316634952640
def mw177 : ℤ := 198710784133273358263768389120
def mw178 : ℤ := -132473856088848905509178926080
def mw179 : ℤ := 17981791517851715576475180000
def mw180 : ℤ := 492379635316077139089805906560
def mw181 : ℤ := 1997976835316857286275020000
def mw182 : ℤ := 68234904879741310040864483040
def mw183 : ℤ := 371893640239129377298277100480
def mw184 : ℤ := 149033088099955018697826291840
def mw185 : ℤ := 454689800294659943241513929280
def mw186 : ℤ := 61633589415854413567011816960
def mw187 : ℤ := -243157332816879872819289978480
def mw188 : ℤ := -325953492872410438762526807280
def mw189 : ℤ := 19613583598740222185671239390
def mw190 : ℤ := 318420676208413594158317476320
def mw191 : ℤ := 70671548629123290660214996320
def mw192 : ℤ := 309821383909209840398189790240
def mw193 : ℤ := 146341591305357065615737587120
def mw194 : ℤ := 278315953185376756803347758200
def mw195 : ℤ := 66841205038394728924949530200
def mw196 : ℤ := 729210485482639256470844160600
def mw197 : ℤ := -636841352416827188316634952640
def mw198 : ℤ := 10773510618723574142668141440
def mw199 : ℤ := 460209544298361980971063051200
def mw200 : ℤ := -460209544298361980971063051200
def mw201 : ℤ := 176284107708783189220875893760
def mw202 : ℤ := 44505652439298319961088983040
def mw203 : ℤ := 18020905017122975417802992640
def mw204 : ℤ := 58925995185844008220050577980
def mw205 : ℤ := 286231163037927477508246710420
def mw206 : ℤ := 290430569483573759304249800160
def mw207 : ℤ := 219389957999532748583297180220
def mw208 : ℤ := 1733299966991102900571941760
def mw209 : ℤ := -1034262920683373904844171730880
def mw210 : ℤ := 33900789943996767157860748800
def mw211 : ℤ := -48895370111533798785376080000
def mw212 : ℤ := 150298177432420833222498800800
def mw213 : ℤ := 89121606717859638566599373600
def mw214 : ℤ := 8789655092124220996014444930
def mw215 : ℤ := 160988981482491092698896011520
def mw216 : ℤ := -218318484800220703036318929840
def mw217 : ℤ := -301114644855751268979555758640
def mw218 : ℤ := 574161711128971326801520036320
def mw219 : ℤ := 58076302659285822327537270240
def mw220 : ℤ := 642835282922777760175460012640
def mw221 : ℤ := 23739516762382605640567282080
def mw222 : ℤ := 58542885749688845083251550605
def mw223 : ℤ := 386216914174089780866106466080
def mw224 : ℤ := 202731601515635460393658740480
def mw225 : ℤ := -202731601515635460393658740480
def mw226 : ℤ := 242000282231805266133060489120
def mw227 : ℤ := 107528449307639503337606543040
def mw228 : ℤ := 253743058085240875356927540000
def mw229 : ℤ := 335205457604484365902837666560
def mw230 : ℤ := -467679313693333271412016592640
def mw231 : ℤ := 175763354187380813378471026080
def mw232 : ℤ := -41291521263215050583017080000
def mw233 : ℤ := 26713056498719675449779773632
def mw234 : ℤ := 58382735718244214468052029168
def mw235 : ℤ := 286774422505527271260245259232
def mw236 : ℤ := 289344050548374171800252702536
def mw237 : ℤ := 219933217467132542335295729032
def mw238 : ℤ := 33118464022212226377294731520
def mw239 : ℤ := -49677696033318339565942097280
def mw240 : ℤ := 28062118108526895766533800640
def mw241 : ℤ := 154975197117175315850254434240
def mw242 : ℤ := 56382468924578260172309939520
def mw243 : ℤ := 27893199604293278779994922270
def mw244 : ℤ := 629319604159935528612107768160
def mw245 : ℤ := 30497356143803721422243404320
def mw246 : ℤ := 160463962813688740363246602240
def mw247 : ℤ := 145215284741786879652124900080
def mw248 : ℤ := 1406156560922503282142448831360
def mw249 : ℤ := 703078280461251641071224415680
def mw250 : ℤ := 347458827538056505322086111440
def mw251 : ℤ := 637840340834485616959772462640
def mw252 : ℤ := -1141208848744805471124090979200
def mw253 : ℤ := -1265690797492386947488169825280
def mw254 : ℤ := -3184206762084135941583174763200
def mw255 : ℤ := 1371507797515309059215064968448
def mw256 : ℤ := 120903649431638376808666062720
def mw257 : ℤ := 1190450549416698672856870272
def mw258 : ℤ := 902382662379148378846080
def mw259 : ℤ := 796051690521033985395793690800
def mw260 : ℤ := 8990895758925857788237590000
def mw261 : ℤ := 505973869703573036065621142640
def mw262 : ℤ := 569837201267641062364115881920
def mw263 : ℤ := 501370531075002996878043496560
def mw264 : ℤ := 409956430936472386506673748160
def mw265 : ℤ := 140178942755535292474960414320
def mw266 : ℤ := 202268070889841949503242935840
def mw267 : ℤ := -1592103381042067970791587381600
def mw268 : ℤ := 862288618565458438150383153840
def mw269 : ℤ := 1592103381042067970791587381600
def mw270 : ℤ := 877915461386750017938768843600
def mw271 : ℤ := 192523271871723197565650904960
def mw272 : ℤ := 24838848016659169782971048640
def mw273 : ℤ := 1801127277604394653732154918400
def mw274 : ℤ := 195617028002498277914709647040
def mw275 : ℤ := 1173790966985448194478758994240
def mw276 : ℤ := 49677696033318339565942097280
def mw277 : ℤ := 45216435757481943563166230400
def mw278 : ℤ := 871149867827514846532489120320
def mw279 : ℤ := 400418533519522002456949308240
def mw280 : ℤ := 191024789245235554600944639960
def mw281 : ℤ := 1583676358745553759393031852800
def mw282 : ℤ := 1273235158022543400601144300800
def mw283 : ℤ := 1055784239163702506262021235200
def mw284 : ℤ := 144571827824118622695050424960
def mw285 : ℤ := 881630144318456348268906611340
def mw286 : ℤ := 1018570366623943015082815218240
def mw287 : ℤ := 98899853348184435670613490000
def mw288 : ℤ := 102352357319611965061296724560
def mw289 : ℤ := 1428455758384048579997088076800
def mw290 : ℤ := 2996965252975285929412530000
def mw291 : ℤ := 1391241885844289088817882059840
def mw292 : ℤ := 194249523857436962260992522240
def mw293 : ℤ := 177114874517759594173897950720
def mw294 : ℤ := 240702485278553894166886737240
def mw295 : ℤ := 193674106528865707362545316480
def mw296 : ℤ := 175404606346728364336846533600
def mw297 : ℤ := 54808500546412029077096348640
def mw298 : ℤ := -24838848016659169782971048640
def mw299 : ℤ := 3050080698689555612346118224
def mw300 : ℤ := 1686415401428062433141426112
def mw301 : ℤ := 192549829594580332407117699072
def mw302 : ℤ := -192549829594580332407117699072
def mw303 : ℤ := 48801291179032889797537891584
def mw304 : ℤ := 265672311776639391260846926080
def mw305 : ℤ := 60175621319638473541721684310
def mw306 : ℤ := 169915053992982225784067789760
def mw307 : ℤ := 13670601502090230187646192400
def mw308 : ℤ := 263946059790925626565505308800
def mw309 : ℤ := 170778179985839108131738598400
def mw310 : ℤ := 242200967905041537131593002240
def mw311 : ℤ := 74516544049977509348913145920
def mw312 : ℤ := 749241313243821482353132500
def mw313 : ℤ := 25588089329902991265324181140
def mw314 : ℤ := 142845575838404857999708807680
def mw315 : ℤ := 55887408037483132011684859440
def mw316 : ℤ := 173894135859228820228422618480
def mw317 : ℤ := -123078925014336749914161276480
def mw318 : ℤ := 121100483952520768565796501120
def mw319 : ℤ := 104791665038107701490362271200
def mw320 : ℤ := 27181364857355111792390383200
def mw321 : ℤ := 275569845023946809622100869600
def mw322 : ℤ := -242200967905041537131593002240
def mw323 : ℤ := -175964039860617084377003539200
def mw324 : ℤ := 6811153723920821947232892240
def mw325 : ℤ := -391234056004996555829419294080
def mw326 : ℤ := 3190325011148728451228701380
def wb0 : Weights := [(6,mw0),(7,mw1),(16,mw2),(17,mw3),(18,mw4),(22,mw5),(24,mw6),(27,mw7),(28,mw6),(30,mw8)]
def wb0q : List (ℤ × Form) := [(mw0,RowTable.r37.form),(mw1,RowTable.r188.form),(mw2,RowTable.r16.form),(mw3,RowTable.r139.form),(mw4,RowTable.r460.form),(mw5,RowTable.r98.form),(mw6,RowTable.r1134.form),(mw7,RowTable.r454.form),(mw6,RowTable.r1285.form),(mw8,RowTable.r1839.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(32,mw9),(34,mw10),(37,mw3),(39,mw6),(42,mw11),(47,mw12),(49,mw13),(52,mw14),(53,mw15),(60,mw16),(62,mw17),(63,mw18)]
def wb1q : List (ℤ × Form) := [(mw9,RowTable.r302.form),(mw10,RowTable.r203.form),(mw3,RowTable.r293.form),(mw6,RowTable.r147.form),(mw11,RowTable.r1249.form),(mw12,RowTable.r304.form),(mw13,RowTable.r1075.form),(mw14,RowTable.r41.form),(mw15,RowTable.r70.form),(mw16,RowTable.r104.form),(mw17,RowTable.r1135.form),(mw18,RowTable.r1102.form)]
theorem wb1_scan_common : scanOk common rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_common : valid rows common wb1 = true := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).2
def wb2 : Weights := [(69,mw19),(76,mw20),(78,mw21),(79,mw6),(86,mw19),(88,mw22),(91,mw23),(92,mw24),(93,mw24),(95,mw25)]
def wb2q : List (ℤ × Form) := [(mw19,RowTable.r1054.form),(mw20,RowTable.r131.form),(mw21,RowTable.r115.form),(mw6,RowTable.r1074.form),(mw19,RowTable.r1049.form),(mw22,RowTable.r1837.form),(mw23,RowTable.r214.form),(mw24,RowTable.r380.form),(mw24,RowTable.r1046.form),(mw25,RowTable.r458.form)]
theorem wb2_scan_common : scanOk common rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_common : valid rows common wb2 = true := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).2
def wb3 : Weights := [(96,mw26),(98,mw27),(100,mw3),(101,mw24),(102,mw28),(103,mw6),(106,mw29),(112,mw30),(114,mw6),(117,mw31),(118,mw32),(120,mw33),(121,mw34),(123,mw35),(125,mw36)]
def wb3q : List (ℤ × Form) := [(mw26,RowTable.r353.form),(mw27,RowTable.r1129.form),(mw3,RowTable.r53.form),(mw24,RowTable.r1044.form),(mw28,RowTable.r471.form),(mw6,RowTable.r273.form),(mw29,RowTable.r1250.form),(mw30,RowTable.r404.form),(mw6,RowTable.r165.form),(mw31,RowTable.r1283.form),(mw32,RowTable.r54.form),(mw33,RowTable.r88.form),(mw34,RowTable.r421.form),(mw35,RowTable.r186.form),(mw36,RowTable.r1104.form)]
theorem wb3_scan_common : scanOk common rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_common : valid rows common wb3 = true := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).2
def wb4 : Weights := [(130,mw37),(132,mw38),(139,mw39),(140,mw40),(145,mw41),(146,mw42),(147,mw43),(151,mw44),(153,mw45),(158,mw27),(159,mw6)]
def wb4q : List (ℤ × Form) := [(mw37,RowTable.r441.form),(mw38,RowTable.r356.form),(mw39,RowTable.r200.form),(mw40,RowTable.r246.form),(mw41,RowTable.r1251.form),(mw42,RowTable.r60.form),(mw43,RowTable.r250.form),(mw44,RowTable.r15.form),(mw45,RowTable.r212.form),(mw27,RowTable.r29.form),(mw6,RowTable.r142.form)]
theorem wb4_scan_common : scanOk common rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_common : valid rows common wb4 = true := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).2
def wb5 : Weights := [(171,mw46),(172,mw47),(175,mw6),(180,mw48),(184,mw49),(185,mw50),(186,mw51),(190,mw52),(191,mw53)]
def wb5q : List (ℤ × Form) := [(mw46,RowTable.r80.form),(mw47,RowTable.r274.form),(mw6,RowTable.r235.form),(mw48,RowTable.r32.form),(mw49,RowTable.r306.form),(mw50,RowTable.r251.form),(mw51,RowTable.r392.form),(mw52,RowTable.r1284.form),(mw53,RowTable.r234.form)]
theorem wb5_scan_common : scanOk common rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_common : valid rows common wb5 = true := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).2
def wb6 : Weights := [(194,mw29),(195,mw41),(197,mw54),(201,mw6),(202,mw55),(205,mw56),(206,mw3),(207,mw57),(210,mw13),(222,mw58),(223,mw43)]
def wb6q : List (ℤ × Form) := [(mw29,RowTable.r379.form),(mw41,RowTable.r255.form),(mw54,RowTable.r57.form),(mw6,RowTable.r332.form),(mw55,RowTable.r184.form),(mw56,RowTable.r447.form),(mw3,RowTable.r312.form),(mw57,RowTable.r1084.form),(mw13,RowTable.r1089.form),(mw58,RowTable.r1163.form),(mw43,RowTable.r272.form)]
theorem wb6_scan_common : scanOk common rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_common : valid rows common wb6 = true := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).2
def wb7 : Weights := [(229,mw59),(233,mw60),(234,mw6),(240,mw61),(242,mw62),(245,mw8),(250,mw63),(252,mw64),(255,mw65)]
def wb7q : List (ℤ × Form) := [(mw59,RowTable.r112.form),(mw60,RowTable.r111.form),(mw6,RowTable.r1072.form),(mw61,RowTable.r1063.form),(mw62,RowTable.r145.form),(mw8,RowTable.r303.form),(mw63,RowTable.r103.form),(mw64,RowTable.r105.form),(mw65,RowTable.r124.form)]
theorem wb7_scan_common : scanOk common rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_common : valid rows common wb7 = true := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).2
def wb8 : Weights := [(259,mw66),(263,mw67),(265,mw42),(267,mw6),(268,mw68),(269,mw55),(270,mw69),(271,mw70),(273,mw71),(275,mw72),(277,mw43),(278,mw73),(279,mw74),(281,mw75),(282,mw76),(283,mw77),(284,mw55),(285,mw15),(287,mw76)]
def wb8q : List (ℤ × Form) := [(mw66,RowTable.r409.form),(mw67,RowTable.r1105.form),(mw42,RowTable.r1282.form),(mw6,RowTable.r300.form),(mw68,RowTable.r439.form),(mw55,RowTable.r465.form),(mw69,RowTable.r1048.form),(mw70,RowTable.r202.form),(mw71,RowTable.r1203.form),(mw72,RowTable.r0.form),(mw43,RowTable.r360.form),(mw73,RowTable.r396.form),(mw74,RowTable.r261.form),(mw75,RowTable.r127.form),(mw76,RowTable.r403.form),(mw77,RowTable.r163.form),(mw55,RowTable.r1047.form),(mw15,RowTable.r221.form),(mw76,RowTable.r79.form)]
theorem wb8_scan_common : scanOk common rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_common : valid rows common wb8 = true := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).2
def wb9 : Weights := [(289,mw25),(293,mw78),(296,mw19),(297,mw14),(299,mw79),(301,mw80),(302,mw81),(303,mw19),(305,mw71),(310,mw73)]
def wb9q : List (ℤ × Form) := [(mw25,RowTable.r94.form),(mw78,RowTable.r1210.form),(mw19,RowTable.r198.form),(mw14,RowTable.r1127.form),(mw79,RowTable.r412.form),(mw80,RowTable.r389.form),(mw81,RowTable.r259.form),(mw19,RowTable.r1050.form),(mw71,RowTable.r1061.form),(mw73,RowTable.r204.form)]
theorem wb9_scan_common : scanOk common rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_common : valid rows common wb9 = true := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).2
def wb10 : Weights := [(325,mw51),(326,mw48),(329,mw19),(333,mw64),(335,mw6),(337,mw66),(339,mw6),(341,mw82),(346,mw83),(348,mw24),(349,mw84),(350,mw85),(351,mw43)]
def wb10q : List (ℤ × Form) := [(mw51,RowTable.r281.form),(mw48,RowTable.r1288.form),(mw19,RowTable.r269.form),(mw64,RowTable.r446.form),(mw6,RowTable.r1077.form),(mw66,RowTable.r448.form),(mw6,RowTable.r252.form),(mw82,RowTable.r452.form),(mw83,RowTable.r1085.form),(mw24,RowTable.r122.form),(mw84,RowTable.r473.form),(mw85,RowTable.r1211.form),(mw43,RowTable.r287.form)]
theorem wb10_scan_common : scanOk common rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_common : valid rows common wb10 = true := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).2
def wb11 : Weights := [(353,mw24),(354,mw61),(355,mw86),(356,mw87),(358,mw79),(360,mw88),(363,mw89),(366,mw6),(372,mw6)]
def wb11q : List (ℤ × Form) := [(mw24,RowTable.r128.form),(mw61,RowTable.r1205.form),(mw86,RowTable.r231.form),(mw87,RowTable.r407.form),(mw79,RowTable.r1838.form),(mw88,RowTable.r110.form),(mw89,RowTable.r191.form),(mw6,RowTable.r133.form),(mw6,RowTable.r257.form)]
theorem wb11_scan_common : scanOk common rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_common : valid rows common wb11 = true := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).2
def wb12 : Weights := [(385,mw19),(388,mw6),(389,mw90),(391,mw91),(392,mw31),(394,mw65),(396,mw6),(403,mw26),(406,mw13),(408,mw92),(413,mw92),(414,mw38)]
def wb12q : List (ℤ × Form) := [(mw19,RowTable.r268.form),(mw6,RowTable.r1071.form),(mw90,RowTable.r143.form),(mw91,RowTable.r249.form),(mw31,RowTable.r107.form),(mw65,RowTable.r1836.form),(mw6,RowTable.r23.form),(mw26,RowTable.r1103.form),(mw13,RowTable.r321.form),(mw92,RowTable.r222.form),(mw92,RowTable.r43.form),(mw38,RowTable.r434.form)]
theorem wb12_scan_common : scanOk common rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_common : valid rows common wb12 = true := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).1
theorem wb12q_eq : pairs rows wb12 = wb12q := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).2
def wb13 : Weights := [(416,mw6),(417,mw34),(419,mw93),(420,mw88),(421,mw6),(422,mw6),(425,mw45),(431,mw94),(437,mw16),(442,mw95),(445,mw96)]
def wb13q : List (ℤ × Form) := [(mw6,RowTable.r276.form),(mw34,RowTable.r463.form),(mw93,RowTable.r482.form),(mw88,RowTable.r370.form),(mw6,RowTable.r146.form),(mw6,RowTable.r238.form),(mw45,RowTable.r190.form),(mw94,RowTable.r307.form),(mw16,RowTable.r228.form),(mw95,RowTable.r1840.form),(mw96,RowTable.r47.form)]
theorem wb13_scan_common : scanOk common rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_common : valid rows common wb13 = true := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).1
theorem wb13q_eq : pairs rows wb13 = wb13q := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).2
def wb14 : Weights := [(450,mw6),(451,mw43),(455,mw19),(456,mw97),(458,mw98),(461,mw64),(467,mw36),(468,mw99),(469,mw100),(471,mw19),(472,mw6),(475,mw101),(479,mw97)]
def wb14q : List (ℤ × Form) := [(mw6,RowTable.r7.form),(mw43,RowTable.r22.form),(mw19,RowTable.r2.form),(mw97,RowTable.r187.form),(mw98,RowTable.r436.form),(mw64,RowTable.r25.form),(mw36,RowTable.r429.form),(mw99,RowTable.r398.form),(mw100,RowTable.r422.form),(mw19,RowTable.r1052.form),(mw6,RowTable.r84.form),(mw101,RowTable.r438.form),(mw97,RowTable.r464.form)]
theorem wb14_scan_common : scanOk common rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_common : valid rows common wb14 = true := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).1
theorem wb14q_eq : pairs rows wb14 = wb14q := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).2
def wb15 : Weights := [(484,mw24),(485,mw15),(487,mw67),(489,mw15),(490,mw45),(498,mw102),(499,mw102),(500,mw11),(505,mw103),(506,mw104),(509,mw105),(510,mw106)]
def wb15q : List (ℤ × Form) := [(mw24,RowTable.r34.form),(mw15,RowTable.r320.form),(mw67,RowTable.r138.form),(mw15,RowTable.r296.form),(mw45,RowTable.r334.form),(mw102,RowTable.r1204.form),(mw102,RowTable.r1062.form),(mw11,RowTable.r327.form),(mw103,RowTable.r425.form),(mw104,RowTable.r224.form),(mw105,RowTable.r483.form),(mw106,RowTable.r426.form)]
theorem wb15_scan_common : scanOk common rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_common : valid rows common wb15 = true := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).1
theorem wb15q_eq : pairs rows wb15 = wb15q := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).2
def wb16 : Weights := [(514,mw62),(517,mw58),(520,mw19),(523,mw16),(524,mw24),(525,mw107),(530,mw24),(531,mw52),(534,mw108),(536,mw49),(537,mw22),(539,mw43),(542,mw78)]
def wb16q : List (ℤ × Form) := [(mw62,RowTable.r166.form),(mw58,RowTable.r461.form),(mw19,RowTable.r180.form),(mw16,RowTable.r225.form),(mw24,RowTable.r348.form),(mw107,RowTable.r415.form),(mw24,RowTable.r207.form),(mw52,RowTable.r18.form),(mw108,RowTable.r183.form),(mw49,RowTable.r1128.form),(mw22,RowTable.r243.form),(mw43,RowTable.r215.form),(mw78,RowTable.r69.form)]
theorem wb16_scan_common : scanOk common rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_common : valid rows common wb16 = true := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).1
theorem wb16q_eq : pairs rows wb16 = wb16q := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).2
def wb17 : Weights := [(544,mw97),(549,mw109),(550,mw32),(553,mw19),(560,mw110),(561,mw51),(564,mw6),(565,mw44),(566,mw111),(567,mw84),(570,mw6),(575,mw112)]
def wb17q : List (ℤ × Form) := [(mw97,RowTable.r30.form),(mw109,RowTable.r354.form),(mw32,RowTable.r1162.form),(mw19,RowTable.r457.form),(mw110,RowTable.r351.form),(mw51,RowTable.r333.form),(mw6,RowTable.r459.form),(mw44,RowTable.r1073.form),(mw111,RowTable.r1080.form),(mw84,RowTable.r1164.form),(mw6,RowTable.r181.form),(mw112,RowTable.r1083.form)]
theorem wb17_scan_common : scanOk common rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_common : valid rows common wb17 = true := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).1
theorem wb17q_eq : pairs rows wb17 = wb17q := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).2
def wb18 : Weights := [(578,mw37),(579,mw45),(583,mw24),(590,mw113),(591,mw25),(593,mw114),(595,mw6),(599,mw115),(601,mw116),(602,mw117),(604,mw6)]
def wb18q : List (ℤ × Form) := [(mw37,RowTable.r470.form),(mw45,RowTable.r363.form),(mw24,RowTable.r350.form),(mw113,RowTable.r485.form),(mw25,RowTable.r486.form),(mw114,RowTable.r5909.form),(mw6,RowTable.r5911.form),(mw115,RowTable.r491.form),(mw116,RowTable.r5914.form),(mw117,RowTable.r5915.form),(mw6,RowTable.r5917.form)]
theorem wb18_scan_common : scanOk common rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_common : valid rows common wb18 = true := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).1
theorem wb18q_eq : pairs rows wb18 = wb18q := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).2
def wb19 : Weights := [(608,mw118),(609,mw119),(610,mw110),(612,mw120),(615,mw107),(617,mw107),(619,mw121),(621,mw113),(622,mw25),(624,mw114),(626,mw6),(629,mw122),(632,mw123),(633,mw124),(635,mw125),(639,mw118)]
def wb19q : List (ℤ × Form) := [(mw118,RowTable.r496.form),(mw119,RowTable.r497.form),(mw110,RowTable.r5920.form),(mw120,RowTable.r5922.form),(mw107,RowTable.r5925.form),(mw107,RowTable.r5927.form),(mw121,RowTable.r5929.form),(mw113,RowTable.r5931.form),(mw25,RowTable.r5932.form),(mw114,RowTable.r5934.form),(mw6,RowTable.r5936.form),(mw122,RowTable.r5939.form),(mw123,RowTable.r5942.form),(mw124,RowTable.r5943.form),(mw125,RowTable.r5945.form),(mw118,RowTable.r5949.form)]
theorem wb19_scan_common : scanOk common rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_common : valid rows common wb19 = true := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).1
theorem wb19q_eq : pairs rows wb19 = wb19q := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).2
def wb20 : Weights := [(640,mw119),(642,mw126),(643,mw127),(646,mw115),(648,mw90),(649,mw128),(650,mw129),(651,mw64),(653,mw130),(654,mw131),(655,mw132),(658,mw133),(660,mw134),(662,mw115),(664,mw135),(666,mw136),(668,mw137),(670,mw138)]
def wb20q : List (ℤ × Form) := [(mw119,RowTable.r5950.form),(mw126,RowTable.r5952.form),(mw127,RowTable.r5953.form),(mw115,RowTable.r5956.form),(mw90,RowTable.r5958.form),(mw128,RowTable.r5959.form),(mw129,RowTable.r5960.form),(mw64,RowTable.r5961.form),(mw130,RowTable.r5963.form),(mw131,RowTable.r5964.form),(mw132,RowTable.r5965.form),(mw133,RowTable.r5968.form),(mw134,RowTable.r5970.form),(mw115,RowTable.r5971.form),(mw135,RowTable.r5973.form),(mw136,RowTable.r5975.form),(mw137,RowTable.r5977.form),(mw138,RowTable.r5979.form)]
theorem wb20_scan_common : scanOk common rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_common : valid rows common wb20 = true := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).1
theorem wb20q_eq : pairs rows wb20 = wb20q := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).2
def wb21 : Weights := [(672,mw118),(673,mw119),(674,mw139),(676,mw140),(677,mw141),(678,mw142),(680,mw143),(681,mw144),(682,mw145),(684,mw146),(685,mw147),(687,mw148),(688,mw25),(690,mw149),(691,mw6),(694,mw150),(695,mw151),(696,mw152),(697,mw153),(699,mw154),(700,mw6),(701,mw155)]
def wb21q : List (ℤ × Form) := [(mw118,RowTable.r5980.form),(mw119,RowTable.r5981.form),(mw139,RowTable.r5982.form),(mw140,RowTable.r5984.form),(mw141,RowTable.r5985.form),(mw142,RowTable.r5986.form),(mw143,RowTable.r5987.form),(mw144,RowTable.r5988.form),(mw145,RowTable.r5989.form),(mw146,RowTable.r5991.form),(mw147,RowTable.r5992.form),(mw148,RowTable.r520.form),(mw25,RowTable.r5994.form),(mw149,RowTable.r5996.form),(mw6,RowTable.r5997.form),(mw150,RowTable.r6000.form),(mw151,RowTable.r6001.form),(mw152,RowTable.r527.form),(mw153,RowTable.r6002.form),(mw154,RowTable.r6004.form),(mw6,RowTable.r6005.form),(mw155,RowTable.r6006.form)]
theorem wb21_scan_common : scanOk common rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_common : valid rows common wb21 = true := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).1
theorem wb21q_eq : pairs rows wb21 = wb21q := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).2
def wb22 : Weights := [(705,mw151),(706,mw152),(707,mw153),(709,mw154),(710,mw6),(711,mw155),(713,mw151),(714,mw152),(715,mw153),(717,mw154),(718,mw6),(719,mw155),(722,mw156),(725,mw157),(727,mw158),(728,mw159),(729,mw156),(732,mw160),(734,mw6)]
def wb22q : List (ℤ × Form) := [(mw151,RowTable.r6010.form),(mw152,RowTable.r533.form),(mw153,RowTable.r6011.form),(mw154,RowTable.r6013.form),(mw6,RowTable.r6014.form),(mw155,RowTable.r6015.form),(mw151,RowTable.r6017.form),(mw152,RowTable.r539.form),(mw153,RowTable.r6018.form),(mw154,RowTable.r6020.form),(mw6,RowTable.r6021.form),(mw155,RowTable.r6022.form),(mw156,RowTable.r545.form),(mw157,RowTable.r6027.form),(mw158,RowTable.r6029.form),(mw159,RowTable.r6030.form),(mw156,RowTable.r552.form),(mw160,RowTable.r6033.form),(mw6,RowTable.r6035.form)]
theorem wb22_scan_common : scanOk common rows.toList 0 wb22 wb22q = true := by decide +kernel
theorem wb22_valid_common : valid rows common wb22 = true := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).1
theorem wb22q_eq : pairs rows wb22 = wb22q := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).2
def wb23 : Weights := [(737,mw156),(740,mw161),(743,mw156),(746,mw161),(748,mw162),(749,mw163),(752,mw164),(754,mw158),(755,mw165),(756,mw156),(760,mw166),(762,mw167),(766,mw168),(767,mw169)]
def wb23q : List (ℤ × Form) := [(mw156,RowTable.r559.form),(mw161,RowTable.r6040.form),(mw156,RowTable.r566.form),(mw161,RowTable.r6045.form),(mw162,RowTable.r572.form),(mw163,RowTable.r6047.form),(mw164,RowTable.r6050.form),(mw158,RowTable.r6052.form),(mw165,RowTable.r6053.form),(mw156,RowTable.r578.form),(mw166,RowTable.r6057.form),(mw167,RowTable.r6059.form),(mw168,RowTable.r6062.form),(mw169,RowTable.r6063.form)]
theorem wb23_scan_common : scanOk common rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_common : valid rows common wb23 = true := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).1
theorem wb23q_eq : pairs rows wb23 = wb23q := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).2
def wb24 : Weights := [(769,mw170),(772,mw156),(777,mw161),(778,mw171),(779,mw172),(780,mw173),(781,mw174),(783,mw175),(787,mw5),(788,mw176),(791,mw6),(795,mw5),(796,mw176),(798,mw6),(799,mw15)]
def wb24q : List (ℤ × Form) := [(mw170,RowTable.r6065.form),(mw156,RowTable.r591.form),(mw161,RowTable.r6071.form),(mw171,RowTable.r6072.form),(mw172,RowTable.r6073.form),(mw173,RowTable.r6074.form),(mw174,RowTable.r6075.form),(mw175,RowTable.r6077.form),(mw5,RowTable.r6081.form),(mw176,RowTable.r6082.form),(mw6,RowTable.r6085.form),(mw5,RowTable.r6089.form),(mw176,RowTable.r6090.form),(mw6,RowTable.r6092.form),(mw15,RowTable.r6093.form)]
theorem wb24_scan_common : scanOk common rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_common : valid rows common wb24 = true := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).1
theorem wb24q_eq : pairs rows wb24 = wb24q := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).2
def wb25 : Weights := [(803,mw5),(804,mw176),(806,mw177),(807,mw178),(809,mw179),(811,mw180),(812,mw114),(813,mw181),(814,mw182),(818,mw5),(819,mw183),(820,mw128),(821,mw177),(824,mw184),(825,mw185),(826,mw186),(827,mw187),(828,mw188),(829,mw189),(830,mw174)]
def wb25q : List (ℤ × Form) := [(mw5,RowTable.r6097.form),(mw176,RowTable.r6098.form),(mw177,RowTable.r6100.form),(mw178,RowTable.r6101.form),(mw179,RowTable.r6103.form),(mw180,RowTable.r6105.form),(mw114,RowTable.r6106.form),(mw181,RowTable.r6107.form),(mw182,RowTable.r6108.form),(mw5,RowTable.r6112.form),(mw183,RowTable.r6113.form),(mw128,RowTable.r6114.form),(mw177,RowTable.r6115.form),(mw184,RowTable.r6118.form),(mw185,RowTable.r6119.form),(mw186,RowTable.r6120.form),(mw187,RowTable.r6121.form),(mw188,RowTable.r6122.form),(mw189,RowTable.r6123.form),(mw174,RowTable.r6124.form)]
theorem wb25_scan_common : scanOk common rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_common : valid rows common wb25 = true := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).1
theorem wb25q_eq : pairs rows wb25 = wb25q := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).2
def wb26 : Weights := [(834,mw190),(836,mw6),(837,mw173),(838,mw174),(842,mw175),(845,mw173),(846,mw174),(850,mw175),(854,mw191),(856,mw192),(858,mw157),(859,mw193),(860,mw173),(861,mw174)]
def wb26q : List (ℤ × Form) := [(mw190,RowTable.r6128.form),(mw6,RowTable.r6130.form),(mw173,RowTable.r6131.form),(mw174,RowTable.r6132.form),(mw175,RowTable.r6136.form),(mw173,RowTable.r6138.form),(mw174,RowTable.r6139.form),(mw175,RowTable.r6143.form),(mw191,RowTable.r6147.form),(mw192,RowTable.r6149.form),(mw157,RowTable.r6151.form),(mw193,RowTable.r6152.form),(mw173,RowTable.r6153.form),(mw174,RowTable.r6154.form)]
theorem wb26_scan_common : scanOk common rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_common : valid rows common wb26 = true := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).1
theorem wb26q_eq : pairs rows wb26 = wb26q := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).2
def wb27 : Weights := [(866,mw175),(867,mw173),(869,mw194),(870,mw195),(872,mw196),(874,mw64),(877,mw5),(878,mw197),(881,mw6),(882,mw198),(885,mw199),(886,mw200),(887,mw201),(889,mw202),(890,mw64),(893,mw5),(894,mw197),(895,mw15)]
def wb27q : List (ℤ × Form) := [(mw175,RowTable.r6159.form),(mw173,RowTable.r6160.form),(mw194,RowTable.r6162.form),(mw195,RowTable.r6163.form),(mw196,RowTable.r6165.form),(mw64,RowTable.r6167.form),(mw5,RowTable.r6170.form),(mw197,RowTable.r6171.form),(mw6,RowTable.r6174.form),(mw198,RowTable.r6175.form),(mw199,RowTable.r6178.form),(mw200,RowTable.r6179.form),(mw201,RowTable.r6180.form),(mw202,RowTable.r6182.form),(mw64,RowTable.r6183.form),(mw5,RowTable.r6186.form),(mw197,RowTable.r6187.form),(mw15,RowTable.r6188.form)]
theorem wb27_scan_common : scanOk common rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_common : valid rows common wb27 = true := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).1
theorem wb27q_eq : pairs rows wb27 = wb27q := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).2
def wb28 : Weights := [(896,mw6),(898,mw64),(901,mw5),(902,mw197),(905,mw6),(906,mw203),(908,mw204),(909,mw205),(912,mw206),(913,mw207),(914,mw208),(916,mw184),(917,mw185),(918,mw209),(920,mw210),(921,mw211),(923,mw212),(924,mw213),(925,mw214),(926,mw174)]
def wb28q : List (ℤ × Form) := [(mw6,RowTable.r6189.form),(mw64,RowTable.r6191.form),(mw5,RowTable.r6194.form),(mw197,RowTable.r6195.form),(mw6,RowTable.r6198.form),(mw203,RowTable.r6199.form),(mw204,RowTable.r6201.form),(mw205,RowTable.r6202.form),(mw206,RowTable.r6205.form),(mw207,RowTable.r6206.form),(mw208,RowTable.r6207.form),(mw184,RowTable.r6209.form),(mw185,RowTable.r6210.form),(mw209,RowTable.r6211.form),(mw210,RowTable.r6213.form),(mw211,RowTable.r6214.form),(mw212,RowTable.r6216.form),(mw213,RowTable.r6217.form),(mw214,RowTable.r6218.form),(mw174,RowTable.r3180.form)]
theorem wb28_scan_common : scanOk common rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_common : valid rows common wb28 = true := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).1
theorem wb28q_eq : pairs rows wb28 = wb28q := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).2
def wb29 : Weights := [(928,mw175),(932,mw5),(933,mw176),(936,mw6),(940,mw5),(941,mw176),(943,mw6),(944,mw15),(948,mw5),(949,mw176),(951,mw177),(952,mw178),(954,mw179),(956,mw180),(957,mw114),(958,mw181),(959,mw182)]
def wb29q : List (ℤ × Form) := [(mw175,RowTable.r6220.form),(mw5,RowTable.r6223.form),(mw176,RowTable.r6224.form),(mw6,RowTable.r6227.form),(mw5,RowTable.r6230.form),(mw176,RowTable.r6231.form),(mw6,RowTable.r6233.form),(mw15,RowTable.r6234.form),(mw5,RowTable.r6237.form),(mw176,RowTable.r6238.form),(mw177,RowTable.r6240.form),(mw178,RowTable.r6241.form),(mw179,RowTable.r3212.form),(mw180,RowTable.r6244.form),(mw114,RowTable.r6245.form),(mw181,RowTable.r6246.form),(mw182,RowTable.r6247.form)]
theorem wb29_scan_common : scanOk common rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_common : valid rows common wb29 = true := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).1
theorem wb29q_eq : pairs rows wb29 = wb29q := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).2
def wb30 : Weights := [(963,mw5),(964,mw183),(965,mw128),(966,mw177),(969,mw184),(970,mw185),(971,mw215),(972,mw216),(973,mw217),(975,mw218),(977,mw219),(979,mw190),(981,mw6),(982,mw214),(983,mw174),(987,mw175),(990,mw214),(991,mw174)]
def wb30q : List (ℤ × Form) := [(mw5,RowTable.r6250.form),(mw183,RowTable.r6251.form),(mw128,RowTable.r6252.form),(mw177,RowTable.r6253.form),(mw184,RowTable.r6255.form),(mw185,RowTable.r6256.form),(mw215,RowTable.r6257.form),(mw216,RowTable.r6258.form),(mw217,RowTable.r6259.form),(mw218,RowTable.r3235.form),(mw219,RowTable.r6262.form),(mw190,RowTable.r6263.form),(mw6,RowTable.r6265.form),(mw214,RowTable.r6266.form),(mw174,RowTable.r3243.form),(mw175,RowTable.r6269.form),(mw214,RowTable.r6271.form),(mw174,RowTable.r3251.form)]
theorem wb30_scan_common : scanOk common rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_common : valid rows common wb30 = true := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).1
theorem wb30q_eq : pairs rows wb30 = wb30q := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).2
def wb31 : Weights := [(995,mw175),(999,mw220),(1001,mw221),(1003,mw157),(1004,mw193),(1005,mw214),(1006,mw174),(1011,mw175),(1012,mw222),(1014,mw194),(1015,mw195),(1017,mw196),(1019,mw64),(1022,mw5),(1023,mw197)]
def wb31q : List (ℤ × Form) := [(mw175,RowTable.r6274.form),(mw220,RowTable.r3258.form),(mw221,RowTable.r6279.form),(mw157,RowTable.r6280.form),(mw193,RowTable.r6281.form),(mw214,RowTable.r6282.form),(mw174,RowTable.r3266.form),(mw175,RowTable.r6287.form),(mw222,RowTable.r6288.form),(mw194,RowTable.r6289.form),(mw195,RowTable.r6290.form),(mw196,RowTable.r6292.form),(mw64,RowTable.r6294.form),(mw5,RowTable.r6296.form),(mw197,RowTable.r3286.form)]
theorem wb31_scan_common : scanOk common rows.toList 0 wb31 wb31q = true := by decide +kernel
theorem wb31_valid_common : valid rows common wb31 = true := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).1
theorem wb31q_eq : pairs rows wb31 = wb31q := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).2
def wb32 : Weights := [(1026,mw6),(1028,mw223),(1030,mw224),(1031,mw225),(1032,mw226),(1034,mw227),(1036,mw228),(1038,mw229),(1039,mw230),(1040,mw231),(1041,mw227),(1042,mw232),(1043,mw64),(1046,mw5),(1047,mw197),(1050,mw6),(1051,mw233),(1053,mw234),(1054,mw235)]
def wb32q : List (ℤ × Form) := [(mw6,RowTable.r6299.form),(mw223,RowTable.r3292.form),(mw224,RowTable.r6302.form),(mw225,RowTable.r3295.form),(mw226,RowTable.r6303.form),(mw227,RowTable.r6305.form),(mw228,RowTable.r3301.form),(mw229,RowTable.r6308.form),(mw230,RowTable.r3304.form),(mw231,RowTable.r6309.form),(mw227,RowTable.r6310.form),(mw232,RowTable.r6311.form),(mw64,RowTable.r6312.form),(mw5,RowTable.r6314.form),(mw197,RowTable.r3312.form),(mw6,RowTable.r6317.form),(mw233,RowTable.r6318.form),(mw234,RowTable.r6319.form),(mw235,RowTable.r6320.form)]
theorem wb32_scan_common : scanOk common rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_common : valid rows common wb32 = true := (scan_valid_pairs rows common wb32 wb32q wb32_scan_common).1
theorem wb32q_eq : pairs rows wb32 = wb32q := (scan_valid_pairs rows common wb32 wb32q wb32_scan_common).2
def wb33 : Weights := [(1057,mw236),(1058,mw237),(1059,mw64),(1061,mw184),(1062,mw185),(1063,mw209),(1065,mw238),(1066,mw239),(1067,mw240),(1068,mw241),(1069,mw242),(1070,mw173),(1071,mw174),(1073,mw175),(1077,mw5),(1078,mw176),(1081,mw6),(1085,mw5),(1086,mw176)]
def wb33q : List (ℤ × Form) := [(mw236,RowTable.r6322.form),(mw237,RowTable.r6323.form),(mw64,RowTable.r6324.form),(mw184,RowTable.r6325.form),(mw185,RowTable.r6326.form),(mw209,RowTable.r3330.form),(mw238,RowTable.r6328.form),(mw239,RowTable.r6329.form),(mw240,RowTable.r6330.form),(mw241,RowTable.r6331.form),(mw242,RowTable.r6332.form),(mw173,RowTable.r6333.form),(mw174,RowTable.r6334.form),(mw175,RowTable.r6336.form),(mw5,RowTable.r6340.form),(mw176,RowTable.r6341.form),(mw6,RowTable.r6344.form),(mw5,RowTable.r6348.form),(mw176,RowTable.r6349.form)]
theorem wb33_scan_common : scanOk common rows.toList 0 wb33 wb33q = true := by decide +kernel
theorem wb33_valid_common : valid rows common wb33 = true := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).1
theorem wb33q_eq : pairs rows wb33 = wb33q := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).2
def wb34 : Weights := [(1088,mw6),(1089,mw15),(1093,mw5),(1094,mw176),(1096,mw177),(1097,mw178),(1099,mw179),(1101,mw180),(1102,mw114),(1103,mw181),(1104,mw182),(1108,mw5),(1109,mw183),(1110,mw128),(1111,mw177),(1114,mw184),(1115,mw185),(1116,mw186),(1117,mw187),(1118,mw188),(1119,mw243)]
def wb34q : List (ℤ × Form) := [(mw6,RowTable.r6351.form),(mw15,RowTable.r6352.form),(mw5,RowTable.r6356.form),(mw176,RowTable.r6357.form),(mw177,RowTable.r6359.form),(mw178,RowTable.r6360.form),(mw179,RowTable.r6362.form),(mw180,RowTable.r6364.form),(mw114,RowTable.r6365.form),(mw181,RowTable.r6366.form),(mw182,RowTable.r6367.form),(mw5,RowTable.r6371.form),(mw183,RowTable.r6372.form),(mw128,RowTable.r6373.form),(mw177,RowTable.r6374.form),(mw184,RowTable.r6377.form),(mw185,RowTable.r6378.form),(mw186,RowTable.r6379.form),(mw187,RowTable.r6380.form),(mw188,RowTable.r6381.form),(mw243,RowTable.r6382.form)]
theorem wb34_scan_common : scanOk common rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_common : valid rows common wb34 = true := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).1
theorem wb34q_eq : pairs rows wb34 = wb34q := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).2
def wb35 : Weights := [(1120,mw174),(1124,mw190),(1126,mw6),(1127,mw173),(1128,mw174),(1132,mw175),(1135,mw173),(1136,mw174),(1140,mw175),(1143,mw203),(1144,mw244),(1146,mw245),(1148,mw246),(1149,mw247),(1150,mw173),(1151,mw174)]
def wb35q : List (ℤ × Form) := [(mw174,RowTable.r6383.form),(mw190,RowTable.r6387.form),(mw6,RowTable.r6389.form),(mw173,RowTable.r6390.form),(mw174,RowTable.r6391.form),(mw175,RowTable.r6395.form),(mw173,RowTable.r6397.form),(mw174,RowTable.r6398.form),(mw175,RowTable.r6402.form),(mw203,RowTable.r6405.form),(mw244,RowTable.r6406.form),(mw245,RowTable.r6408.form),(mw246,RowTable.r6410.form),(mw247,RowTable.r6411.form),(mw173,RowTable.r6412.form),(mw174,RowTable.r6413.form)]
theorem wb35_scan_common : scanOk common rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_common : valid rows common wb35 = true := (scan_valid_pairs rows common wb35 wb35q wb35_scan_common).1
theorem wb35q_eq : pairs rows wb35 = wb35q := (scan_valid_pairs rows common wb35 wb35q wb35_scan_common).2
def wb36 : Weights := [(1156,mw175),(1157,mw173),(1159,mw194),(1160,mw195),(1162,mw196),(1164,mw64),(1167,mw5),(1168,mw197),(1171,mw6),(1172,mw198),(1175,mw199),(1176,mw200),(1177,mw201),(1179,mw202),(1180,mw64),(1183,mw5)]
def wb36q : List (ℤ × Form) := [(mw175,RowTable.r6418.form),(mw173,RowTable.r6419.form),(mw194,RowTable.r6421.form),(mw195,RowTable.r6422.form),(mw196,RowTable.r6424.form),(mw64,RowTable.r6426.form),(mw5,RowTable.r6429.form),(mw197,RowTable.r6430.form),(mw6,RowTable.r6433.form),(mw198,RowTable.r6434.form),(mw199,RowTable.r6437.form),(mw200,RowTable.r6438.form),(mw201,RowTable.r6439.form),(mw202,RowTable.r6441.form),(mw64,RowTable.r6442.form),(mw5,RowTable.r6445.form)]
theorem wb36_scan_common : scanOk common rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_common : valid rows common wb36 = true := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).1
theorem wb36q_eq : pairs rows wb36 = wb36q := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).2
def wb37 : Weights := [(1184,mw197),(1185,mw15),(1186,mw6),(1188,mw64),(1191,mw5),(1192,mw197),(1195,mw6),(1196,mw203),(1198,mw204),(1199,mw205),(1202,mw206),(1203,mw207),(1204,mw208),(1206,mw184),(1207,mw185),(1208,mw209),(1210,mw210),(1211,mw211),(1213,mw212),(1214,mw213),(1215,mw248)]
def wb37q : List (ℤ × Form) := [(mw197,RowTable.r6446.form),(mw15,RowTable.r6447.form),(mw6,RowTable.r6448.form),(mw64,RowTable.r6450.form),(mw5,RowTable.r6453.form),(mw197,RowTable.r6454.form),(mw6,RowTable.r6457.form),(mw203,RowTable.r6458.form),(mw204,RowTable.r6460.form),(mw205,RowTable.r6461.form),(mw206,RowTable.r6464.form),(mw207,RowTable.r6465.form),(mw208,RowTable.r6466.form),(mw184,RowTable.r6468.form),(mw185,RowTable.r6469.form),(mw209,RowTable.r6470.form),(mw210,RowTable.r6472.form),(mw211,RowTable.r6473.form),(mw212,RowTable.r6475.form),(mw213,RowTable.r6476.form),(mw248,RowTable.r6477.form)]
theorem wb37_scan_common : scanOk common rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_common : valid rows common wb37 = true := (scan_valid_pairs rows common wb37 wb37q wb37_scan_common).1
theorem wb37q_eq : pairs rows wb37 = wb37q := (scan_valid_pairs rows common wb37 wb37q wb37_scan_common).2
def wb38 : Weights := [(1216,mw249),(1217,mw157),(1218,mw4),(1219,mw250),(1220,mw6),(1221,mw251),(1223,mw252),(1224,mw131),(1225,mw6),(1227,mw253),(1229,mw254),(1234,mw255),(1238,mw256),(1244,mw257)]
def wb38q : List (ℤ × Form) := [(mw249,RowTable.r6478.form),(mw157,RowTable.r6479.form),(mw4,RowTable.r6480.form),(mw250,RowTable.r886.form),(mw6,RowTable.r887.form),(mw251,RowTable.r6481.form),(mw252,RowTable.r6482.form),(mw131,RowTable.r6483.form),(mw6,RowTable.r6484.form),(mw253,RowTable.r6486.form),(mw254,RowTable.r6488.form),(mw255,RowTable.r6491.form),(mw256,RowTable.r906.form),(mw257,RowTable.r6498.form)]
theorem wb38_scan_common : scanOk common rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_common : valid rows common wb38 = true := (scan_valid_pairs rows common wb38 wb38q wb38_scan_common).1
theorem wb38q_eq : pairs rows wb38 = wb38q := (scan_valid_pairs rows common wb38 wb38q wb38_scan_common).2
def wb39 : Weights := [(1353,mw258),(1360,mw259)]
def wb39q : List (ℤ × Form) := [(mw258,RowTable.r6607.form),(mw259,RowTable.r1028.form)]
theorem wb39_scan_active0_0 : scanOk active0_0 rows.toList 0 wb39 wb39q = true := by decide +kernel
theorem wb39_valid_active0_0 : valid rows active0_0 wb39 = true := (scan_valid_pairs rows active0_0 wb39 wb39q wb39_scan_active0_0).1
theorem wb39q_eq : pairs rows wb39 = wb39q := (scan_valid_pairs rows active0_0 wb39 wb39q wb39_scan_active0_0).2
theorem wb39_scan_active0_1 : scanOk active0_1 rows.toList 0 wb39 wb39q = true := by decide +kernel
theorem wb39_valid_active0_1 : valid rows active0_1 wb39 = true := (scan_valid_pairs rows active0_1 wb39 wb39q wb39_scan_active0_1).1
def wb40 : Weights := [(450,mw6),(451,mw43),(455,mw19),(456,mw97),(458,mw98),(461,mw64),(467,mw36),(468,mw99),(469,mw100),(471,mw19),(472,mw6),(475,mw101),(478,mw260),(479,mw97)]
def wb40q : List (ℤ × Form) := [(mw6,RowTable.r7.form),(mw43,RowTable.r22.form),(mw19,RowTable.r2.form),(mw97,RowTable.r187.form),(mw98,RowTable.r436.form),(mw64,RowTable.r25.form),(mw36,RowTable.r429.form),(mw99,RowTable.r398.form),(mw100,RowTable.r422.form),(mw19,RowTable.r1052.form),(mw6,RowTable.r84.form),(mw101,RowTable.r438.form),(mw260,RowTable.r410.form),(mw97,RowTable.r464.form)]
theorem wb40_scan_common : scanOk common rows.toList 0 wb40 wb40q = true := by decide +kernel
theorem wb40_valid_common : valid rows common wb40 = true := (scan_valid_pairs rows common wb40 wb40q wb40_scan_common).1
theorem wb40q_eq : pairs rows wb40 = wb40q := (scan_valid_pairs rows common wb40 wb40q wb40_scan_common).2
def wb41 : Weights := [(484,mw24),(485,mw15),(487,mw67),(489,mw15),(490,mw45),(498,mw102),(499,mw102),(500,mw11),(505,mw103),(506,mw104),(509,mw261),(510,mw106)]
def wb41q : List (ℤ × Form) := [(mw24,RowTable.r34.form),(mw15,RowTable.r320.form),(mw67,RowTable.r138.form),(mw15,RowTable.r296.form),(mw45,RowTable.r334.form),(mw102,RowTable.r1204.form),(mw102,RowTable.r1062.form),(mw11,RowTable.r327.form),(mw103,RowTable.r425.form),(mw104,RowTable.r224.form),(mw261,RowTable.r483.form),(mw106,RowTable.r426.form)]
theorem wb41_scan_common : scanOk common rows.toList 0 wb41 wb41q = true := by decide +kernel
theorem wb41_valid_common : valid rows common wb41 = true := (scan_valid_pairs rows common wb41 wb41q wb41_scan_common).1
theorem wb41q_eq : pairs rows wb41 = wb41q := (scan_valid_pairs rows common wb41 wb41q wb41_scan_common).2
def wb42 : Weights := [(514,mw62),(517,mw58),(520,mw19),(523,mw16),(524,mw24),(525,mw107),(530,mw24),(531,mw52),(534,mw262),(536,mw49),(537,mw22),(539,mw43),(542,mw78)]
def wb42q : List (ℤ × Form) := [(mw62,RowTable.r166.form),(mw58,RowTable.r461.form),(mw19,RowTable.r180.form),(mw16,RowTable.r225.form),(mw24,RowTable.r348.form),(mw107,RowTable.r415.form),(mw24,RowTable.r207.form),(mw52,RowTable.r18.form),(mw262,RowTable.r183.form),(mw49,RowTable.r1128.form),(mw22,RowTable.r243.form),(mw43,RowTable.r215.form),(mw78,RowTable.r69.form)]
theorem wb42_scan_common : scanOk common rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_common : valid rows common wb42 = true := (scan_valid_pairs rows common wb42 wb42q wb42_scan_common).1
theorem wb42q_eq : pairs rows wb42 = wb42q := (scan_valid_pairs rows common wb42 wb42q wb42_scan_common).2
def wb43 : Weights := [(608,mw118),(609,mw119),(610,mw110),(612,mw120),(615,mw107),(617,mw107),(619,mw121),(621,mw113),(622,mw25),(624,mw114),(626,mw6),(630,mw115),(632,mw123),(633,mw136),(635,mw137),(639,mw118)]
def wb43q : List (ℤ × Form) := [(mw118,RowTable.r496.form),(mw119,RowTable.r497.form),(mw110,RowTable.r5920.form),(mw120,RowTable.r5922.form),(mw107,RowTable.r5925.form),(mw107,RowTable.r5927.form),(mw121,RowTable.r5929.form),(mw113,RowTable.r5931.form),(mw25,RowTable.r5932.form),(mw114,RowTable.r5934.form),(mw6,RowTable.r5936.form),(mw115,RowTable.r5940.form),(mw123,RowTable.r5942.form),(mw136,RowTable.r5943.form),(mw137,RowTable.r5945.form),(mw118,RowTable.r5949.form)]
theorem wb43_scan_common : scanOk common rows.toList 0 wb43 wb43q = true := by decide +kernel
theorem wb43_valid_common : valid rows common wb43 = true := (scan_valid_pairs rows common wb43 wb43q wb43_scan_common).1
theorem wb43q_eq : pairs rows wb43 = wb43q := (scan_valid_pairs rows common wb43 wb43q wb43_scan_common).2
def wb44 : Weights := [(928,mw175),(932,mw5),(933,mw176),(936,mw6),(940,mw5),(941,mw176),(943,mw6),(944,mw15),(948,mw5),(949,mw176),(951,mw177),(952,mw178),(956,mw263),(957,mw114),(958,mw181),(959,mw182)]
def wb44q : List (ℤ × Form) := [(mw175,RowTable.r6220.form),(mw5,RowTable.r6223.form),(mw176,RowTable.r6224.form),(mw6,RowTable.r6227.form),(mw5,RowTable.r6230.form),(mw176,RowTable.r6231.form),(mw6,RowTable.r6233.form),(mw15,RowTable.r6234.form),(mw5,RowTable.r6237.form),(mw176,RowTable.r6238.form),(mw177,RowTable.r6240.form),(mw178,RowTable.r6241.form),(mw263,RowTable.r6244.form),(mw114,RowTable.r6245.form),(mw181,RowTable.r6246.form),(mw182,RowTable.r6247.form)]
theorem wb44_scan_common : scanOk common rows.toList 0 wb44 wb44q = true := by decide +kernel
theorem wb44_valid_common : valid rows common wb44 = true := (scan_valid_pairs rows common wb44 wb44q wb44_scan_common).1
theorem wb44q_eq : pairs rows wb44 = wb44q := (scan_valid_pairs rows common wb44 wb44q wb44_scan_common).2
def wb45 : Weights := [(69,mw19),(78,mw21),(79,mw6),(86,mw19),(88,mw22),(91,mw23),(92,mw24),(93,mw24),(95,mw25)]
def wb45q : List (ℤ × Form) := [(mw19,RowTable.r1054.form),(mw21,RowTable.r115.form),(mw6,RowTable.r1074.form),(mw19,RowTable.r1049.form),(mw22,RowTable.r1837.form),(mw23,RowTable.r214.form),(mw24,RowTable.r380.form),(mw24,RowTable.r1046.form),(mw25,RowTable.r458.form)]
theorem wb45_scan_common : scanOk common rows.toList 0 wb45 wb45q = true := by decide +kernel
theorem wb45_valid_common : valid rows common wb45 = true := (scan_valid_pairs rows common wb45 wb45q wb45_scan_common).1
theorem wb45q_eq : pairs rows wb45 = wb45q := (scan_valid_pairs rows common wb45 wb45q wb45_scan_common).2
def wb46 : Weights := [(353,mw24),(354,mw61),(355,mw86),(356,mw87),(357,mw20),(358,mw79),(360,mw88),(363,mw89),(366,mw6),(372,mw6)]
def wb46q : List (ℤ × Form) := [(mw24,RowTable.r128.form),(mw61,RowTable.r1205.form),(mw86,RowTable.r231.form),(mw87,RowTable.r407.form),(mw20,RowTable.r153.form),(mw79,RowTable.r1838.form),(mw88,RowTable.r110.form),(mw89,RowTable.r191.form),(mw6,RowTable.r133.form),(mw6,RowTable.r257.form)]
theorem wb46_scan_common : scanOk common rows.toList 0 wb46 wb46q = true := by decide +kernel
theorem wb46_valid_common : valid rows common wb46 = true := (scan_valid_pairs rows common wb46 wb46q wb46_scan_common).1
theorem wb46q_eq : pairs rows wb46 = wb46q := (scan_valid_pairs rows common wb46 wb46q wb46_scan_common).2
def wb47 : Weights := [(995,mw175),(999,mw264),(1001,mw265),(1003,mw157),(1004,mw193),(1005,mw214),(1006,mw174),(1011,mw175),(1012,mw222),(1014,mw194),(1015,mw195),(1017,mw196),(1019,mw64),(1022,mw5),(1023,mw197)]
def wb47q : List (ℤ × Form) := [(mw175,RowTable.r6274.form),(mw264,RowTable.r3258.form),(mw265,RowTable.r6279.form),(mw157,RowTable.r6280.form),(mw193,RowTable.r6281.form),(mw214,RowTable.r6282.form),(mw174,RowTable.r3266.form),(mw175,RowTable.r6287.form),(mw222,RowTable.r6288.form),(mw194,RowTable.r6289.form),(mw195,RowTable.r6290.form),(mw196,RowTable.r6292.form),(mw64,RowTable.r6294.form),(mw5,RowTable.r6296.form),(mw197,RowTable.r3286.form)]
theorem wb47_scan_common : scanOk common rows.toList 0 wb47 wb47q = true := by decide +kernel
theorem wb47_valid_common : valid rows common wb47 = true := (scan_valid_pairs rows common wb47 wb47q wb47_scan_common).1
theorem wb47q_eq : pairs rows wb47 = wb47q := (scan_valid_pairs rows common wb47 wb47q wb47_scan_common).2
def wb48 : Weights := [(229,mw59),(233,mw15),(234,mw6),(240,mw61),(242,mw62),(245,mw8),(250,mw63),(252,mw64),(255,mw65)]
def wb48q : List (ℤ × Form) := [(mw59,RowTable.r112.form),(mw15,RowTable.r111.form),(mw6,RowTable.r1072.form),(mw61,RowTable.r1063.form),(mw62,RowTable.r145.form),(mw8,RowTable.r303.form),(mw63,RowTable.r103.form),(mw64,RowTable.r105.form),(mw65,RowTable.r124.form)]
theorem wb48_scan_common : scanOk common rows.toList 0 wb48 wb48q = true := by decide +kernel
theorem wb48_valid_common : valid rows common wb48 = true := (scan_valid_pairs rows common wb48 wb48q wb48_scan_common).1
theorem wb48q_eq : pairs rows wb48 = wb48q := (scan_valid_pairs rows common wb48 wb48q wb48_scan_common).2
def wb49 : Weights := [(353,mw24),(354,mw61),(355,mw86),(356,mw87),(357,mw20),(358,mw79),(360,mw88),(363,mw89),(366,mw6),(372,mw6),(383,mw219)]
def wb49q : List (ℤ × Form) := [(mw24,RowTable.r128.form),(mw61,RowTable.r1205.form),(mw86,RowTable.r231.form),(mw87,RowTable.r407.form),(mw20,RowTable.r153.form),(mw79,RowTable.r1838.form),(mw88,RowTable.r110.form),(mw89,RowTable.r191.form),(mw6,RowTable.r133.form),(mw6,RowTable.r257.form),(mw219,RowTable.r62.form)]
theorem wb49_scan_common : scanOk common rows.toList 0 wb49 wb49q = true := by decide +kernel
theorem wb49_valid_common : valid rows common wb49 = true := (scan_valid_pairs rows common wb49 wb49q wb49_scan_common).1
theorem wb49q_eq : pairs rows wb49 = wb49q := (scan_valid_pairs rows common wb49 wb49q wb49_scan_common).2
def wb50 : Weights := [(963,mw5),(964,mw183),(965,mw128),(966,mw177),(969,mw184),(970,mw185),(971,mw215),(972,mw216),(973,mw217),(975,mw174),(979,mw190),(981,mw6),(982,mw214),(983,mw174),(987,mw175),(990,mw214),(991,mw174)]
def wb50q : List (ℤ × Form) := [(mw5,RowTable.r6250.form),(mw183,RowTable.r6251.form),(mw128,RowTable.r6252.form),(mw177,RowTable.r6253.form),(mw184,RowTable.r6255.form),(mw185,RowTable.r6256.form),(mw215,RowTable.r6257.form),(mw216,RowTable.r6258.form),(mw217,RowTable.r6259.form),(mw174,RowTable.r3235.form),(mw190,RowTable.r6263.form),(mw6,RowTable.r6265.form),(mw214,RowTable.r6266.form),(mw174,RowTable.r3243.form),(mw175,RowTable.r6269.form),(mw214,RowTable.r6271.form),(mw174,RowTable.r3251.form)]
theorem wb50_scan_common : scanOk common rows.toList 0 wb50 wb50q = true := by decide +kernel
theorem wb50_valid_common : valid rows common wb50 = true := (scan_valid_pairs rows common wb50 wb50q wb50_scan_common).1
theorem wb50q_eq : pairs rows wb50 = wb50q := (scan_valid_pairs rows common wb50 wb50q wb50_scan_common).2
def wb51 : Weights := [(1216,mw249),(1217,mw157),(1218,mw4),(1220,mw268),(1221,mw251),(1222,mw259),(1223,mw252),(1224,mw131),(1225,mw6),(1227,mw253),(1229,mw254),(1234,mw255),(1238,mw256),(1244,mw257)]
def wb51q : List (ℤ × Form) := [(mw249,RowTable.r6478.form),(mw157,RowTable.r6479.form),(mw4,RowTable.r6480.form),(mw268,RowTable.r887.form),(mw251,RowTable.r6481.form),(mw259,RowTable.r889.form),(mw252,RowTable.r6482.form),(mw131,RowTable.r6483.form),(mw6,RowTable.r6484.form),(mw253,RowTable.r6486.form),(mw254,RowTable.r6488.form),(mw255,RowTable.r6491.form),(mw256,RowTable.r906.form),(mw257,RowTable.r6498.form)]
theorem wb51_scan_common : scanOk common rows.toList 0 wb51 wb51q = true := by decide +kernel
theorem wb51_valid_common : valid rows common wb51 = true := (scan_valid_pairs rows common wb51 wb51q wb51_scan_common).1
theorem wb51q_eq : pairs rows wb51 = wb51q := (scan_valid_pairs rows common wb51 wb51q wb51_scan_common).2
def wb52 : Weights := [(289,mw25),(293,mw78),(295,93452628503690194983306942880),(296,mw19),(297,mw14),(299,mw79),(301,mw80),(302,mw81),(303,mw19),(305,mw71),(310,mw73)]
def wb52q : List (ℤ × Form) := [(mw25,RowTable.r94.form),(mw78,RowTable.r1210.form),(93452628503690194983306942880,RowTable.r362.form),(mw19,RowTable.r198.form),(mw14,RowTable.r1127.form),(mw79,RowTable.r412.form),(mw80,RowTable.r389.form),(mw81,RowTable.r259.form),(mw19,RowTable.r1050.form),(mw71,RowTable.r1061.form),(mw73,RowTable.r204.form)]
theorem wb52_scan_common : scanOk common rows.toList 0 wb52 wb52q = true := by decide +kernel
theorem wb52_valid_common : valid rows common wb52 = true := (scan_valid_pairs rows common wb52 wb52q wb52_scan_common).1
theorem wb52q_eq : pairs rows wb52 = wb52q := (scan_valid_pairs rows common wb52 wb52q wb52_scan_common).2
def wb53 : Weights := [(353,mw24),(354,mw61),(355,mw86),(356,mw87),(357,69713111741307589342739660800),(358,mw79),(360,mw88),(363,mw89),(366,mw6),(372,mw6)]
def wb53q : List (ℤ × Form) := [(mw24,RowTable.r128.form),(mw61,RowTable.r1205.form),(mw86,RowTable.r231.form),(mw87,RowTable.r407.form),(69713111741307589342739660800,RowTable.r153.form),(mw79,RowTable.r1838.form),(mw88,RowTable.r110.form),(mw89,RowTable.r191.form),(mw6,RowTable.r133.form),(mw6,RowTable.r257.form)]
theorem wb53_scan_common : scanOk common rows.toList 0 wb53 wb53q = true := by decide +kernel
theorem wb53_valid_common : valid rows common wb53 = true := (scan_valid_pairs rows common wb53 wb53q wb53_scan_common).1
theorem wb53q_eq : pairs rows wb53 = wb53q := (scan_valid_pairs rows common wb53 wb53q wb53_scan_common).2
def wb54 : Weights := [(544,mw97),(549,mw109),(550,mw32),(553,mw19),(560,mw110),(561,mw51),(564,mw6),(565,31380372173770658083219632640),(566,mw111),(567,mw84),(570,mw6),(575,mw112)]
def wb54q : List (ℤ × Form) := [(mw97,RowTable.r30.form),(mw109,RowTable.r354.form),(mw32,RowTable.r1162.form),(mw19,RowTable.r457.form),(mw110,RowTable.r351.form),(mw51,RowTable.r333.form),(mw6,RowTable.r459.form),(31380372173770658083219632640,RowTable.r1073.form),(mw111,RowTable.r1080.form),(mw84,RowTable.r1164.form),(mw6,RowTable.r181.form),(mw112,RowTable.r1083.form)]
theorem wb54_scan_common : scanOk common rows.toList 0 wb54 wb54q = true := by decide +kernel
theorem wb54_valid_common : valid rows common wb54 = true := (scan_valid_pairs rows common wb54 wb54q wb54_scan_common).1
theorem wb54q_eq : pairs rows wb54 = wb54q := (scan_valid_pairs rows common wb54 wb54q wb54_scan_common).2
def wb55 : Weights := [(995,mw175),(999,503409059440162581489980691040),(1003,mw157),(1004,193067905557202163107391058560),(1005,mw214),(1006,mw174),(1011,mw175),(1012,mw222),(1014,mw194),(1015,mw195),(1017,mw196),(1019,mw64),(1022,mw5),(1023,mw197)]
def wb55q : List (ℤ × Form) := [(mw175,RowTable.r6274.form),(503409059440162581489980691040,RowTable.r3258.form),(mw157,RowTable.r6280.form),(193067905557202163107391058560,RowTable.r6281.form),(mw214,RowTable.r6282.form),(mw174,RowTable.r3266.form),(mw175,RowTable.r6287.form),(mw222,RowTable.r6288.form),(mw194,RowTable.r6289.form),(mw195,RowTable.r6290.form),(mw196,RowTable.r6292.form),(mw64,RowTable.r6294.form),(mw5,RowTable.r6296.form),(mw197,RowTable.r3286.form)]
theorem wb55_scan_common : scanOk common rows.toList 0 wb55 wb55q = true := by decide +kernel
theorem wb55_valid_common : valid rows common wb55 = true := (scan_valid_pairs rows common wb55 wb55q wb55_scan_common).1
theorem wb55q_eq : pairs rows wb55 = wb55q := (scan_valid_pairs rows common wb55 wb55q wb55_scan_common).2
def wb56 : Weights := [(1216,mw249),(1217,mw157),(1218,mw4),(1220,611623628792878303374192492800),(1221,338778432179167296910634076400),(1222,496989781865715665346655304560),(1223,mw252),(1224,mw131),(1225,mw6),(1227,mw253),(1229,mw254),(1234,mw255),(1238,mw256),(1244,mw257)]
def wb56q : List (ℤ × Form) := [(mw249,RowTable.r6478.form),(mw157,RowTable.r6479.form),(mw4,RowTable.r6480.form),(611623628792878303374192492800,RowTable.r887.form),(338778432179167296910634076400,RowTable.r6481.form),(496989781865715665346655304560,RowTable.r889.form),(mw252,RowTable.r6482.form),(mw131,RowTable.r6483.form),(mw6,RowTable.r6484.form),(mw253,RowTable.r6486.form),(mw254,RowTable.r6488.form),(mw255,RowTable.r6491.form),(mw256,RowTable.r906.form),(mw257,RowTable.r6498.form)]
theorem wb56_scan_common : scanOk common rows.toList 0 wb56 wb56q = true := by decide +kernel
theorem wb56_valid_common : valid rows common wb56 = true := (scan_valid_pairs rows common wb56 wb56q wb56_scan_common).1
theorem wb56q_eq : pairs rows wb56 = wb56q := (scan_valid_pairs rows common wb56 wb56q wb56_scan_common).2
def wb57 : Weights := [(1216,mw249),(1217,mw157),(1218,mw4),(1219,mw250),(1220,mw268),(1221,mw251),(1222,mw259),(1223,mw252),(1224,mw131),(1225,mw6),(1227,mw253),(1229,mw254),(1234,mw255),(1238,mw256),(1244,mw257)]
def wb57q : List (ℤ × Form) := [(mw249,RowTable.r6478.form),(mw157,RowTable.r6479.form),(mw4,RowTable.r6480.form),(mw250,RowTable.r886.form),(mw268,RowTable.r887.form),(mw251,RowTable.r6481.form),(mw259,RowTable.r889.form),(mw252,RowTable.r6482.form),(mw131,RowTable.r6483.form),(mw6,RowTable.r6484.form),(mw253,RowTable.r6486.form),(mw254,RowTable.r6488.form),(mw255,RowTable.r6491.form),(mw256,RowTable.r906.form),(mw257,RowTable.r6498.form)]
theorem wb57_scan_common : scanOk common rows.toList 0 wb57 wb57q = true := by decide +kernel
theorem wb57_valid_common : valid rows common wb57 = true := (scan_valid_pairs rows common wb57 wb57q wb57_scan_common).1
theorem wb57q_eq : pairs rows wb57 = wb57q := (scan_valid_pairs rows common wb57 wb57q wb57_scan_common).2
def wb58 : Weights := [(1216,mw249),(1217,mw157),(1218,mw4),(1219,mw250),(1220,mw6),(1221,mw251),(1222,mw259),(1223,mw252),(1224,mw131),(1225,mw6),(1227,mw253),(1229,mw254),(1234,mw255),(1238,mw256),(1244,mw257)]
def wb58q : List (ℤ × Form) := [(mw249,RowTable.r6478.form),(mw157,RowTable.r6479.form),(mw4,RowTable.r6480.form),(mw250,RowTable.r886.form),(mw6,RowTable.r887.form),(mw251,RowTable.r6481.form),(mw259,RowTable.r889.form),(mw252,RowTable.r6482.form),(mw131,RowTable.r6483.form),(mw6,RowTable.r6484.form),(mw253,RowTable.r6486.form),(mw254,RowTable.r6488.form),(mw255,RowTable.r6491.form),(mw256,RowTable.r906.form),(mw257,RowTable.r6498.form)]
theorem wb58_scan_common : scanOk common rows.toList 0 wb58 wb58q = true := by decide +kernel
theorem wb58_valid_common : valid rows common wb58 = true := (scan_valid_pairs rows common wb58 wb58q wb58_scan_common).1
theorem wb58q_eq : pairs rows wb58 = wb58q := (scan_valid_pairs rows common wb58 wb58q wb58_scan_common).2
def wb59 : Weights := [(1353,mw258),(1365,mw259),(1373,mw267)]
def wb59q : List (ℤ × Form) := [(mw258,RowTable.r6607.form),(mw259,RowTable.r1033.form),(mw267,RowTable.r1041.form)]
theorem wb59_scan_active5_0 : scanOk active5_0 rows.toList 0 wb59 wb59q = true := by decide +kernel
theorem wb59_valid_active5_0 : valid rows active5_0 wb59 = true := (scan_valid_pairs rows active5_0 wb59 wb59q wb59_scan_active5_0).1
theorem wb59q_eq : pairs rows wb59 = wb59q := (scan_valid_pairs rows active5_0 wb59 wb59q wb59_scan_active5_0).2
theorem wb59_scan_active5_1 : scanOk active5_1 rows.toList 0 wb59 wb59q = true := by decide +kernel
theorem wb59_valid_active5_1 : valid rows active5_1 wb59 = true := (scan_valid_pairs rows active5_1 wb59 wb59q wb59_scan_active5_1).1
end j4_W
end ProximityPrize.SubmissionBinaryLower.BetaKernel
