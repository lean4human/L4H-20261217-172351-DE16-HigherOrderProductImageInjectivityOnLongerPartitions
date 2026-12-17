import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  let left : List ℕ := [90, 50, 45, 25, 12, 12]
  let right : List ℕ := [75, 75, 36, 20, 18, 10]
  have hleft : ballantinePartitionOfWeight 234 left := by
    unfold ballantinePartitionOfWeight left
    decide
  have hright : ballantinePartitionOfWeight 234 right := by
    unfold ballantinePartitionOfWeight right
    decide
  have hleftLength : 3 < left.length := by decide
  have hrightLength : 3 < right.length := by decide
  have himage : ballantineElementaryImage 3 left = ballantineElementaryImage 3 right := by
    unfold ballantineElementaryImage left right
    decide
  have hne : left ≠ right := by decide
  exact hne
    (conjecture 3 234 (by decide) left right hleft hright hleftLength hrightLength himage)
