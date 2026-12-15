import Eight.DualBox

/-! Witnesses for the two orbits of antiprism contacts. -/
namespace Eight.StressDual

def dual1 : Test :=
  ![![255, -212, 55, 0, 0, 0, 154, 47],
    ![-220, 234, 57, 154, 0, 0, 0, 54],
    ![0, 0, -228, -151, -42, 0, 0, 106],
    ![0, -20, 0, -2, 8, 18, 0, 0],
    ![-17, 0, 0, 0, 12, 40, 0, 0],
    ![0, 0, 0, 0, 2, 23, 0, 0],
    ![-16, 0, 0, 0, 21, 1, -17, 0],
    ![0, 0, 118, 0, 0, -80, -135, -205]]

set_option maxHeartbeats 1500000 in
theorem pass1 : check dual1 1 = true := by decide +kernel

def dual2 : Test :=
  ![![27, 26, -48, 0, 0, 0, 25, 9],
    ![9, -45, 17, -13, 0, 0, 0, -6],
    ![-39, 14, 29, 18, 18, 0, 0, 0],
    ![-2, 3, 0, 0, 0, 5, 0, 0],
    ![0, 0, 7, 0, -15, 0, -3, 0],
    ![0, 2, 0, 0, 0, -7, 0, 0],
    ![8, 0, 0, -2, 0, 0, -19, 0],
    ![0, 3, -2, 0, 0, 5, 0, 0]]

set_option maxHeartbeats 1500000 in
theorem pass2 : check dual2 2 = true := by decide +kernel

end Eight.StressDual
