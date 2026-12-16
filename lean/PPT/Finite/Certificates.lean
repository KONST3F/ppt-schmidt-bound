import PPT.Finite.Cover

/-!
Bisection plans and rule choices.  Regenerate from the repository root with
`python3 computations/finite_cover.py --lean`.  Both the endpoints and the
leaf inequalities are checked by Lean, independently of the generator.
-/

namespace PPT.Finite
open Plan Rule Axis

-- Do not run even the small kernel checks in parallel: keep memory bounded.
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def t6v0 : Checked 6 0 (initial 6 0) :=
  (join .beta
    (join .delta
      ⟨(leaf (first 35)), by decide +kernel⟩
      (join .beta
        (join .delta
          ⟨(split beta
             (leaf (first 35))
             (split delta
               (leaf (first 35))
               (split x
                 (split beta
                   (leaf (first 35))
                   (split delta
                     (leaf (first 35))
                     (split x
                       (leaf (second 28 5))
                       (split beta
                         (leaf (first 35))
                         (split delta (leaf (first 35)) (leaf (second 34 7)))))))
                 (leaf impossible)))), by decide +kernel⟩
          (join .beta
            (join .delta
              (join .x
                (join .beta
                  ⟨(leaf (second 28 5)), by decide +kernel⟩
                  (join .delta
                    ⟨(split x
                       (leaf (second 28 5))
                       (split beta
                         (leaf (first 35))
                         (split delta
                           (leaf (first 35))
                           (split x
                             (leaf (second 28 5))
                             (split beta
                               (leaf (first 30))
                               (split delta
                                 (leaf (first 35))
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5)))))))))), by decide +kernel⟩
                    (join .x
                      ⟨(leaf (second 28 5)), by decide +kernel⟩
                      (join .beta
                        (join .delta
                          ⟨(split x
                             (leaf (second 28 5))
                             (split beta
                               (leaf det)
                               (split delta
                                 (leaf (second 28 5))
                                 (split x (leaf (second 28 5)) (leaf (second 28 5)))))), by decide +kernel⟩
                          ⟨(split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta
                                 (leaf (second 28 5))
                                 (split x (leaf (second 28 5)) (leaf (second 28 5))))
                               (split delta
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5))))
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5))))))), by decide +kernel⟩)
                        (join .delta
                          (join .x
                            ⟨(leaf (second 28 5)), by decide +kernel⟩
                            ⟨(split beta
                               (split delta
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5))))
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5)))))
                               (split delta
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5))))
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5)))))), by decide +kernel⟩)
                          ⟨(split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5))))
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5)))))
                               (split delta
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5))))
                                 (split x (leaf (second 28 5)) (leaf (second 28 5)))))), by decide +kernel⟩)))))
                (join .beta
                  ⟨(split delta
                     (leaf det)
                     (split x (split beta (leaf det) (leaf det)) (leaf impossible))), by decide +kernel⟩
                  (join .delta
                    ⟨(split x
                       (split beta
                         (leaf (first 35))
                         (split delta
                           (leaf impossible)
                           (split x
                             (split beta
                               (leaf (first 30))
                               (split delta
                                 (leaf (first 35))
                                 (split x
                                   (split beta
                                     (split delta (leaf (first 35)) (leaf (second 28 5)))
                                     (split delta (leaf (first 30)) (leaf (second 28 5))))
                                   (leaf impossible))))
                             (leaf impossible))))
                       (leaf impossible)), by decide +kernel⟩
                    (join .x
                      (join .beta
                        (join .delta
                          (join .x
                            (join .beta
                              ⟨(leaf det), by decide +kernel⟩
                              (join .delta
                                ⟨(split x
                                   (split beta (leaf det) (split delta (leaf det) (leaf det)))
                                   (leaf impossible)), by decide +kernel⟩
                                (join .x
                                  (join .beta
                                    ⟨(leaf det), by decide +kernel⟩
                                    (join .delta
                                      ⟨(split x
                                         (split beta (leaf det) (leaf (second 28 5)))
                                         (split beta
                                           (leaf det)
                                           (split delta (leaf det) (leaf det)))), by decide +kernel⟩
                                      (join .x
                                        ⟨(split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5))), by decide +kernel⟩
                                        ⟨(split beta
                                           (split delta (leaf det) (leaf det))
                                           (split delta
                                             (split x
                                               (split beta
                                                 (leaf det)
                                                 (split delta (leaf det) (leaf (second 28 5))))
                                               (leaf impossible))
                                             (split x
                                               (split beta
                                                 (split delta (leaf det) (leaf (second 28 5)))
                                                 (split delta
                                                   (leaf (second 28 5))
                                                   (leaf (second 28 5))))
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))))), by decide +kernel⟩)))
                                  ⟨(leaf impossible), by decide +kernel⟩)))
                            ⟨(leaf impossible), by decide +kernel⟩)
                          (join .x
                            (join .beta
                              (join .delta
                                ⟨(leaf det), by decide +kernel⟩
                                (join .x
                                  ⟨(split beta
                                     (leaf det)
                                     (split delta
                                       (split x (leaf (second 28 5)) (leaf det))
                                       (split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (leaf det)
                                           (split delta (leaf det) (leaf (second 28 5))))))), by decide +kernel⟩
                                  ⟨(split beta
                                     (leaf det)
                                     (split delta
                                       (leaf det)
                                       (split x
                                         (split beta
                                           (leaf det)
                                           (split delta
                                             (leaf det)
                                             (split x
                                               (split beta (leaf det) (leaf det))
                                               (leaf det))))
                                         (leaf impossible)))), by decide +kernel⟩))
                              (join .delta
                                (join .x
                                  (join .beta
                                    ⟨(split delta
                                       (split x
                                         (leaf (second 28 5))
                                         (split beta (leaf det) (leaf det)))
                                       (split x
                                         (split beta (leaf det) (leaf (second 28 5)))
                                         (split beta
                                           (leaf det)
                                           (split delta
                                             (split x (leaf (second 28 5)) (leaf det))
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta
                                                 (leaf det)
                                                 (split delta (leaf det) (leaf (second 28 5))))))))), by decide +kernel⟩
                                    (join .delta
                                      (join .x
                                        ⟨(split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5))), by decide +kernel⟩
                                        (join .beta
                                          ⟨(split delta
                                             (split x
                                               (split beta (leaf det) (leaf (second 28 5)))
                                               (split beta (leaf det) (leaf det)))
                                             (split x
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))
                                               (split beta
                                                 (leaf det)
                                                 (split delta
                                                   (leaf (second 28 5))
                                                   (leaf (second 28 5)))))), by decide +kernel⟩
                                          ⟨(split delta
                                             (split x
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))
                                               (split beta
                                                 (split delta
                                                   (leaf (second 28 5))
                                                   (leaf (second 28 5)))
                                                 (leaf (second 28 5))))
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta
                                                 (split delta
                                                   (leaf (second 28 5))
                                                   (leaf (second 28 5)))
                                                 (split delta
                                                   (leaf (second 28 5))
                                                   (leaf (second 28 5)))))), by decide +kernel⟩))
                                      (join .x
                                        ⟨(split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5))), by decide +kernel⟩
                                        (join .beta
                                          ⟨(split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta
                                                 (split delta
                                                   (leaf (second 28 5))
                                                   (split x
                                                     (leaf (second 28 5))
                                                     (leaf (second 28 5))))
                                                 (split delta
                                                   (leaf (second 28 5))
                                                   (leaf (second 28 5)))))
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta
                                                 (split delta
                                                   (leaf (second 28 5))
                                                   (leaf (second 28 5)))
                                                 (leaf (second 28 5))))), by decide +kernel⟩
                                          ⟨(split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta
                                                 (split delta
                                                   (leaf (second 28 5))
                                                   (leaf (second 28 5)))
                                                 (split delta
                                                   (leaf (second 28 5))
                                                   (leaf (second 28 5)))))
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5))))), by decide +kernel⟩))))
                                  (join .beta
                                    ⟨(split delta
                                       (leaf impossible)
                                       (split x
                                         (split beta
                                           (leaf det)
                                           (split delta
                                             (leaf impossible)
                                             (split x
                                               (split beta (leaf det) (leaf (second 28 5)))
                                               (leaf impossible))))
                                         (leaf impossible))), by decide +kernel⟩
                                    ⟨(split delta
                                       (leaf impossible)
                                       (split x
                                         (split beta
                                           (split delta
                                             (leaf impossible)
                                             (split x
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))
                                               (leaf impossible)))
                                           (split delta
                                             (leaf impossible)
                                             (leaf (second 28 5))))
                                         (leaf impossible))), by decide +kernel⟩))
                                (join .x
                                  (join .beta
                                    (join .delta
                                      ⟨(split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (split delta
                                             (leaf det)
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta (leaf det) (leaf (second 28 5)))))
                                           (split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5))))
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))))), by decide +kernel⟩
                                      ⟨(split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))), by decide +kernel⟩)
                                    ⟨(split delta
                                       (split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5))))
                                           (split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))
                                             (leaf (second 28 5)))))
                                       (split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5))))), by decide +kernel⟩)
                                  (join .beta
                                    (join .delta
                                      (join .x
                                        ⟨(split beta
                                           (split delta
                                             (leaf det)
                                             (split x
                                               (split beta
                                                 (leaf det)
                                                 (split delta (leaf det) (leaf det)))
                                               (leaf impossible)))
                                           (split delta
                                             (split x
                                               (split beta
                                                 (split delta (leaf det) (leaf det))
                                                 (leaf (second 28 5)))
                                               (leaf impossible))
                                             (split x
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))
                                               (leaf impossible)))), by decide +kernel⟩
                                        ⟨(leaf impossible), by decide +kernel⟩)
                                      ⟨(split x
                                         (split beta
                                           (split delta
                                             (split x
                                               (split beta
                                                 (split delta (leaf det) (leaf det))
                                                 (leaf (second 28 5)))
                                               (leaf (second 28 5)))
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5))))
                                           (split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))
                                             (leaf (second 28 5))))
                                         (leaf impossible)), by decide +kernel⟩)
                                    ⟨(split delta
                                       (split x
                                         (split beta
                                           (split delta
                                             (split x
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))
                                               (leaf impossible))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))
                                         (leaf impossible))
                                       (split x
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (leaf (second 28 5)))
                                         (leaf impossible))), by decide +kernel⟩))))
                            ⟨(leaf impossible), by decide +kernel⟩))
                        (join .delta
                          (join .x
                            (join .beta
                              (join .delta
                                (join .x
                                  (join .beta
                                    ⟨(split delta
                                       (leaf (first 30))
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5))))), by decide +kernel⟩
                                    ⟨(split delta
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (leaf impossible))
                                       (split x
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))))
                                         (split beta
                                           (leaf (second 28 5))
                                           (split delta
                                             (leaf impossible)
                                             (leaf (second 28 5)))))), by decide +kernel⟩)
                                  ⟨(leaf impossible), by decide +kernel⟩)
                                (join .x
                                  (join .beta
                                    (join .delta
                                      ⟨(split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (split x
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))
                                               (leaf impossible)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (split x
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))
                                               (leaf impossible))))), by decide +kernel⟩
                                      (join .x
                                        ⟨(split beta
                                           (leaf (second 28 5))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))), by decide +kernel⟩
                                        (join .beta
                                          ⟨(split delta
                                             (split x
                                               (split beta
                                                 (split delta
                                                   (leaf (second 28 5))
                                                   (leaf (second 28 5)))
                                                 (leaf (second 28 5)))
                                               (leaf impossible))
                                             (split x
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5))))), by decide +kernel⟩
                                          ⟨(split delta
                                             (split x
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))
                                               (leaf impossible))
                                             (split x
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))
                                               (leaf (second 28 5)))), by decide +kernel⟩)))
                                    (join .delta
                                      ⟨(split x
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))), by decide +kernel⟩
                                      ⟨(split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (split beta
                                           (split delta
                                             (split x
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))
                                               (leaf impossible))
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5))))
                                           (split delta
                                             (leaf (second 28 5))
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))))), by decide +kernel⟩))
                                  ⟨(leaf impossible), by decide +kernel⟩))
                              (join .delta
                                (join .x
                                  (join .beta
                                    ⟨(split delta
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))
                                         (leaf impossible))
                                       (split x
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))
                                         (split beta
                                           (split delta
                                             (leaf impossible)
                                             (leaf (second 28 5)))
                                           (leaf (second 28 5))))), by decide +kernel⟩
                                    ⟨(split delta
                                       (split x
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))
                                         (leaf impossible))
                                       (split x
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5))))), by decide +kernel⟩)
                                  ⟨(leaf impossible), by decide +kernel⟩)
                                (join .x
                                  (join .beta
                                    (join .delta
                                      ⟨(split x
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))), by decide +kernel⟩
                                      ⟨(split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))), by decide +kernel⟩)
                                    ⟨(split delta
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (leaf (second 28 5))))
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (leaf (second 28 5))))), by decide +kernel⟩)
                                  ⟨(leaf impossible), by decide +kernel⟩)))
                            ⟨(leaf impossible), by decide +kernel⟩)
                          (join .x
                            (join .beta
                              (join .delta
                                (join .x
                                  (join .beta
                                    (join .delta
                                      (join .x
                                        ⟨(split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5))), by decide +kernel⟩
                                        (join .beta
                                          ⟨(split delta
                                             (split x
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5)))
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5))))
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5))))), by decide +kernel⟩
                                          ⟨(split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5))))
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5))))), by decide +kernel⟩))
                                      ⟨(split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5))))
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5))))
                                           (split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (split beta
                                                 (leaf (second 28 5))
                                                 (leaf (second 28 5))))
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))))), by decide +kernel⟩)
                                    (join .delta
                                      ⟨(split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (split beta
                                           (split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5))))
                                           (split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))))), by decide +kernel⟩
                                      ⟨(split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))
                                             (leaf (second 28 5))))), by decide +kernel⟩))
                                  ⟨(split beta
                                     (split delta
                                       (leaf impossible)
                                       (split x
                                         (split beta
                                           (split delta
                                             (leaf impossible)
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf impossible)
                                             (leaf (second 28 5))))
                                         (leaf impossible)))
                                     (split delta
                                       (leaf impossible)
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (leaf impossible)))), by decide +kernel⟩)
                                (join .x
                                  ⟨(split beta
                                     (split delta
                                       (split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))))
                                       (split x (leaf (second 28 5)) (leaf (second 28 5))))
                                     (split delta
                                       (split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5))))
                                       (leaf (second 28 5)))), by decide +kernel⟩
                                  ⟨(split beta
                                     (split delta
                                       (split x
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (leaf (second 28 5)))
                                         (leaf impossible))
                                       (leaf (second 28 5)))
                                     (split delta (leaf (second 28 5)) (leaf impossible))), by decide +kernel⟩))
                              (join .delta
                                (join .x
                                  (join .beta
                                    ⟨(split delta
                                       (split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))))
                                       (split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (leaf (second 28 5))))), by decide +kernel⟩
                                    ⟨(split delta
                                       (split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (leaf (second 28 5))))
                                       (split x (leaf (second 28 5)) (leaf (second 28 5)))), by decide +kernel⟩)
                                  ⟨(split beta
                                     (split delta (leaf impossible) (leaf (second 28 5)))
                                     (split delta (leaf impossible) (leaf (second 28 5)))), by decide +kernel⟩)
                                ⟨(split x
                                   (split beta
                                     (split delta
                                       (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                       (leaf (second 28 5)))
                                     (leaf (second 28 5)))
                                   (leaf (second 28 5))), by decide +kernel⟩))
                            ⟨(leaf impossible), by decide +kernel⟩)))
                      ⟨(leaf impossible), by decide +kernel⟩))))
              (join .x
                (join .beta
                  (join .delta
                    (join .x
                      ⟨(leaf (second 28 5)), by decide +kernel⟩
                      ⟨(split beta
                         (leaf det)
                         (split delta
                           (split x
                             (leaf (second 28 5))
                             (split beta
                               (leaf det)
                               (split delta
                                 (leaf (second 28 5))
                                 (split x (leaf (second 28 5)) (leaf (second 28 5))))))
                           (split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta (leaf (second 28 5)) (leaf (second 28 5)))
                               (split delta
                                 (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                 (leaf (second 28 5))))))), by decide +kernel⟩)
                    (join .x
                      ⟨(split beta
                         (split delta
                           (leaf (second 28 5))
                           (split x
                             (split beta
                               (split delta (leaf (second 28 5)) (leaf impossible))
                               (split delta (leaf (second 28 5)) (leaf impossible)))
                             (split beta
                               (split delta (leaf (second 28 5)) (leaf impossible))
                               (split delta (leaf (second 28 5)) (leaf impossible)))))
                         (split delta (leaf (second 28 5)) (leaf impossible))), by decide +kernel⟩
                      ⟨(split beta
                         (split delta
                           (split x
                             (leaf (second 28 5))
                             (split beta
                               (leaf det)
                               (split delta (leaf (second 28 5)) (leaf impossible))))
                           (split x
                             (split beta
                               (split delta (leaf (second 28 5)) (leaf impossible))
                               (leaf impossible))
                             (leaf impossible)))
                         (split delta
                           (split x
                             (split beta (leaf (second 28 5)) (leaf (second 28 5)))
                             (leaf (second 30 7)))
                           (leaf impossible))), by decide +kernel⟩))
                  (join .delta
                    (join .x
                      ⟨(leaf (second 34 7)), by decide +kernel⟩
                      (join .beta
                        (join .delta
                          ⟨(split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta
                                 (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                 (split x (leaf (second 28 5)) (leaf (second 28 5))))
                               (split delta
                                 (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                 (split x (leaf (second 28 5)) (leaf (second 28 5)))))), by decide +kernel⟩
                          ⟨(split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta (leaf (second 28 5)) (leaf impossible))
                               (leaf (second 28 5)))), by decide +kernel⟩)
                        ⟨(split delta
                           (split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta
                                 (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                 (leaf (second 28 5)))
                               (leaf (second 28 5))))
                           (leaf (second 28 5))), by decide +kernel⟩))
                    ⟨(split x
                       (split beta
                         (split delta (leaf (second 28 5)) (leaf impossible))
                         (leaf impossible))
                       (leaf impossible)), by decide +kernel⟩))
                (join .beta
                  (join .delta
                    (join .x
                      (join .beta
                        ⟨(leaf det), by decide +kernel⟩
                        (join .delta
                          ⟨(split x
                             (split beta
                               (leaf det)
                               (split delta
                                 (leaf det)
                                 (split x
                                   (split beta
                                     (leaf det)
                                     (split delta (leaf det) (leaf (second 28 5))))
                                   (split beta
                                     (leaf det)
                                     (split delta (leaf det) (leaf (second 28 5)))))))
                             (leaf impossible)), by decide +kernel⟩
                          ⟨(split x
                             (split beta
                               (split delta (leaf det) (leaf (second 28 5)))
                               (split delta
                                 (split x
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5)))
                                   (leaf impossible))
                                 (leaf impossible)))
                             (leaf impossible)), by decide +kernel⟩))
                      ⟨(leaf impossible), by decide +kernel⟩)
                    ⟨(split x
                       (split beta
                         (split delta
                           (split x
                             (split beta (leaf det) (leaf impossible))
                             (leaf impossible))
                           (leaf impossible))
                         (leaf impossible))
                       (leaf impossible)), by decide +kernel⟩)
                  (join .delta
                    (join .x
                      (join .beta
                        (join .delta
                          (join .x
                            (join .beta
                              (join .delta
                                (join .x
                                  ⟨(split beta
                                     (split delta
                                       (leaf det)
                                       (split x
                                         (leaf (second 28 5))
                                         (split beta (leaf det) (leaf (second 28 5)))))
                                     (split delta
                                       (split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (split delta (leaf det) (leaf (second 28 5)))
                                           (leaf (second 28 5))))
                                       (split x (leaf (second 28 5)) (leaf (second 28 5))))), by decide +kernel⟩
                                  (join .beta
                                    ⟨(split delta
                                       (leaf det)
                                       (split x
                                         (split beta
                                           (leaf det)
                                           (split delta (leaf det) (leaf det)))
                                         (split beta (leaf det) (leaf det)))), by decide +kernel⟩
                                    ⟨(split delta
                                       (split x
                                         (split beta
                                           (split delta (leaf det) (leaf det))
                                           (split delta
                                             (split x
                                               (leaf (second 28 5))
                                               (leaf (second 28 5)))
                                             (leaf (second 28 5))))
                                         (leaf impossible))
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (leaf impossible))), by decide +kernel⟩))
                                ⟨(split x
                                   (split beta
                                     (split delta
                                       (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                       (leaf (second 28 5)))
                                     (leaf (second 28 5)))
                                   (split beta (leaf (second 28 5)) (leaf impossible))), by decide +kernel⟩)
                              (join .delta
                                ⟨(split x
                                   (split beta
                                     (split delta
                                       (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                       (leaf (second 28 5)))
                                     (split delta
                                       (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                       (leaf (second 28 5))))
                                   (split beta
                                     (split delta
                                       (split x
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (leaf (second 28 5)))
                                         (leaf impossible))
                                       (leaf impossible))
                                     (leaf (second 28 5)))), by decide +kernel⟩
                                ⟨(leaf (second 28 5)), by decide +kernel⟩))
                            ⟨(leaf impossible), by decide +kernel⟩)
                          ⟨(leaf impossible), by decide +kernel⟩)
                        ⟨(split delta
                           (split x
                             (split beta
                               (split delta (leaf (second 28 5)) (leaf impossible))
                               (leaf impossible))
                             (leaf impossible))
                           (leaf impossible)), by decide +kernel⟩)
                      ⟨(leaf impossible), by decide +kernel⟩)
                    ⟨(leaf impossible), by decide +kernel⟩))))
            (join .delta
              (join .x
                (join .beta
                  (join .delta
                    (join .x
                      ⟨(leaf (second 28 5)), by decide +kernel⟩
                      (join .beta
                        ⟨(split delta
                           (leaf (first 35))
                           (split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta
                                 (leaf (first 30))
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 34 7)))))
                               (split delta
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 34 7)) (leaf (second 34 7))))
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 34 7)) (leaf (second 34 7)))))))), by decide +kernel⟩
                        (join .delta
                          ⟨(split x
                             (leaf (second 28 5))
                             (split beta
                               (leaf (first 35))
                               (split delta (leaf (first 35)) (leaf (second 34 7))))), by decide +kernel⟩
                          ⟨(split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 34 7)) (leaf (second 34 7))))
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 34 7)) (leaf (second 34 7)))))
                               (split delta
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 34 7)) (leaf (second 34 7))))
                                 (split x (leaf (second 28 5)) (leaf (second 34 7)))))), by decide +kernel⟩)))
                    (join .x
                      ⟨(leaf (second 28 5)), by decide +kernel⟩
                      (join .beta
                        (join .delta
                          ⟨(split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 34 7)) (leaf (second 34 7))))
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5)))))
                               (split delta
                                 (split x
                                   (leaf (second 28 5))
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5))))
                                 (split x (leaf (second 28 5)) (leaf (second 34 7)))))), by decide +kernel⟩
                          ⟨(split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta
                                 (split x (leaf (second 28 5)) (leaf (second 34 7)))
                                 (leaf (second 34 7)))
                               (split delta
                                 (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                 (leaf (second 28 5))))), by decide +kernel⟩)
                        ⟨(split delta
                           (split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta
                                 (split x (leaf (second 28 5)) (leaf (second 34 7)))
                                 (split x (leaf (second 28 5)) (leaf (second 28 5))))
                               (split delta
                                 (split x (leaf (second 28 5)) (leaf (second 30 7)))
                                 (leaf (second 28 5)))))
                           (leaf (second 34 7))), by decide +kernel⟩)))
                  (join .delta
                    (join .x
                      ⟨(leaf (second 28 5)), by decide +kernel⟩
                      (join .beta
                        (join .delta
                          ⟨(split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta (leaf (first 35)) (leaf (second 34 7)))
                               (split delta (leaf (second 30 7)) (leaf (second 34 7))))), by decide +kernel⟩
                          ⟨(split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta
                                 (split x (leaf (second 28 5)) (leaf (second 34 7)))
                                 (split x (leaf (second 28 5)) (leaf (second 34 7))))
                               (split delta
                                 (split x (leaf (second 28 5)) (leaf (second 34 7)))
                                 (leaf (second 34 7))))), by decide +kernel⟩)
                        ⟨(split delta
                           (split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta (leaf (second 30 7)) (leaf (second 34 7)))
                               (leaf (second 34 7))))
                           (split x
                             (leaf (second 28 5))
                             (split beta
                               (split delta (leaf (second 34 7)) (leaf (second 28 5)))
                               (leaf (second 28 5))))), by decide +kernel⟩))
                    ⟨(split x
                       (leaf (second 30 7))
                       (split beta
                         (split delta
                           (split x
                             (leaf (second 28 5))
                             (split beta (leaf (second 34 7)) (leaf (second 28 5))))
                           (leaf impossible))
                         (leaf (second 28 5)))), by decide +kernel⟩))
                (join .beta
                  (join .delta
                    (join .x
                      (join .beta
                        (join .delta
                          ⟨(leaf impossible), by decide +kernel⟩
                          (join .x
                            (join .beta
                              ⟨(split delta
                                 (leaf (first 30))
                                 (split x
                                   (split beta
                                     (split delta
                                       (leaf (second 28 5))
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (leaf impossible)))
                                     (split delta (leaf (second 28 5)) (leaf (second 28 5))))
                                   (leaf impossible))), by decide +kernel⟩
                              ⟨(split delta
                                 (split x
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5)))
                                   (leaf impossible))
                                 (split x
                                   (split beta
                                     (split delta (leaf (second 28 5)) (leaf (second 28 5)))
                                     (split delta (leaf (second 28 5)) (leaf (second 28 5))))
                                   (leaf impossible))), by decide +kernel⟩)
                            ⟨(leaf impossible), by decide +kernel⟩))
                        ⟨(split delta
                           (leaf impossible)
                           (split x
                             (split beta
                               (split delta
                                 (leaf (second 34 7))
                                 (split x
                                   (split beta
                                     (split delta (leaf (second 28 5)) (leaf (second 28 5)))
                                     (leaf (second 34 7)))
                                   (leaf impossible)))
                               (split delta
                                 (leaf (second 34 7))
                                 (split x
                                   (split beta (leaf (second 34 7)) (leaf (second 28 5)))
                                   (leaf impossible))))
                             (leaf impossible))), by decide +kernel⟩)
                      ⟨(leaf impossible), by decide +kernel⟩)
                    (join .x
                      (join .beta
                        (join .delta
                          (join .x
                            (join .beta
                              (join .delta
                                (join .x
                                  (join .beta
                                    ⟨(split delta
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (leaf impossible))
                                       (split x
                                         (split beta
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5)))
                                           (split delta
                                             (leaf (second 28 5))
                                             (leaf (second 28 5))))
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5))))), by decide +kernel⟩
                                    ⟨(split delta
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (leaf impossible))
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (leaf (second 28 5)))), by decide +kernel⟩)
                                  ⟨(leaf impossible), by decide +kernel⟩)
                                ⟨(split x
                                   (split beta
                                     (split delta
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5))))
                                       (split x
                                         (leaf (second 28 5))
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))))
                                     (split delta
                                       (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                       (split x (leaf (second 28 5)) (leaf (second 28 5)))))
                                   (leaf impossible)), by decide +kernel⟩)
                              (join .delta
                                ⟨(split x
                                   (split beta
                                     (split delta
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (leaf impossible))
                                       (split x
                                         (split beta
                                           (leaf (second 28 5))
                                           (leaf (second 28 5)))
                                         (leaf (second 28 5))))
                                     (split delta (leaf (second 28 5)) (leaf (second 28 5))))
                                   (leaf impossible)), by decide +kernel⟩
                                ⟨(split x
                                   (split beta
                                     (split delta
                                       (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                       (split x (leaf (second 28 5)) (leaf (second 28 5))))
                                     (split delta (leaf (second 28 5)) (leaf (second 28 5))))
                                   (leaf impossible)), by decide +kernel⟩))
                            ⟨(leaf impossible), by decide +kernel⟩)
                          ⟨(split x
                             (split beta
                               (split delta
                                 (split x
                                   (split beta
                                     (split delta
                                       (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                       (leaf (second 28 5)))
                                     (split delta
                                       (split x (leaf (second 28 5)) (leaf (second 28 5)))
                                       (leaf (second 28 5))))
                                   (split beta (leaf (second 28 5)) (leaf impossible)))
                                 (leaf impossible))
                               (leaf (second 28 5)))
                             (leaf impossible)), by decide +kernel⟩)
                        (join .delta
                          (join .x
                            ⟨(split beta
                               (split delta
                                 (split x
                                   (split beta
                                     (split delta (leaf (second 28 5)) (leaf (second 28 5)))
                                     (split delta (leaf (second 28 5)) (leaf (second 28 5))))
                                   (leaf impossible))
                                 (split x
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5)))
                                   (leaf impossible)))
                               (split delta
                                 (split x
                                   (split beta (leaf (second 28 5)) (leaf (second 28 5)))
                                   (leaf impossible))
                                 (leaf impossible))), by decide +kernel⟩
                            ⟨(leaf impossible), by decide +kernel⟩)
                          ⟨(leaf impossible), by decide +kernel⟩))
                      ⟨(leaf impossible), by decide +kernel⟩))
                  ⟨(split delta
                     (split x
                       (split beta
                         (split delta
                           (leaf impossible)
                           (split x
                             (split beta
                               (split delta (leaf (second 30 7)) (leaf (second 30 7)))
                               (split delta (leaf (second 28 5)) (leaf (second 28 5))))
                             (leaf impossible)))
                         (split delta (leaf impossible) (leaf (second 34 7))))
                       (leaf impossible))
                     (leaf impossible)), by decide +kernel⟩))
              ⟨(split x
                 (split beta
                   (split delta
                     (split x
                       (split beta (leaf (second 30 7)) (leaf impossible))
                       (split beta
                         (split delta (leaf (second 28 5)) (leaf impossible))
                         (leaf impossible)))
                     (leaf impossible))
                   (leaf impossible))
                 (leaf impossible)), by decide +kernel⟩)))
        (join .delta
          (join .beta
            (join .delta
              ⟨(leaf (first 35)), by decide +kernel⟩
              ⟨(split x
                 (split beta
                   (split delta
                     (leaf (first 35))
                     (split x
                       (leaf (second 28 5))
                       (split beta
                         (split delta (leaf (first 35)) (leaf (second 34 7)))
                         (split delta (leaf (first 35)) (leaf (second 34 7))))))
                   (split delta
                     (leaf (first 35))
                     (split x
                       (leaf (second 30 7))
                       (split beta
                         (split delta (leaf (second 30 7)) (leaf (second 30 7)))
                         (leaf (second 34 7))))))
                 (leaf impossible)), by decide +kernel⟩)
            ⟨(split delta
               (leaf (first 35))
               (split x
                 (split beta
                   (split delta (leaf (second 34 7)) (leaf (second 30 7)))
                   (leaf (second 34 7)))
                 (leaf impossible))), by decide +kernel⟩)
          (join .beta
            (join .delta
              (join .x
                ⟨(split beta
                   (split delta
                     (split x
                       (leaf (second 30 7))
                       (split beta
                         (split delta
                           (split x
                             (leaf (second 28 5))
                             (split beta (leaf (second 34 7)) (leaf (second 30 7))))
                           (leaf (second 28 5)))
                         (leaf (second 34 7))))
                     (leaf impossible))
                   (leaf impossible)), by decide +kernel⟩
                ⟨(split beta
                   (split delta
                     (split x
                       (split beta
                         (split delta (leaf impossible) (leaf impossible))
                         (leaf impossible))
                       (leaf impossible))
                     (leaf impossible))
                   (leaf impossible)), by decide +kernel⟩)
              ⟨(leaf impossible), by decide +kernel⟩)
            ⟨(leaf impossible), by decide +kernel⟩))))
    ⟨(split delta
       (split beta (leaf (first 35)) (split delta (leaf (first 35)) (leaf impossible)))
       (split beta
         (split delta
           (split beta
             (split delta
               (split x (split beta (leaf (first 40)) (leaf impossible)) (leaf impossible))
               (leaf impossible))
             (leaf impossible))
           (leaf impossible))
         (leaf impossible))), by decide +kernel⟩)

private def t6v2 : Checked 6 2 (initial 6 2) :=
  ⟨(split beta
     (split delta
       (leaf (first 35))
       (split beta
         (split delta
           (leaf (first 35))
           (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)))
         (split delta (leaf impossible) (leaf impossible))))
     (split delta (split beta (leaf (first 35)) (leaf impossible)) (leaf impossible))), by decide +kernel⟩

private def t6v4 : Checked 6 4 (initial 6 4) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t6v6 : Checked 6 6 (initial 6 6) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t7v1 : Checked 7 1 (initial 7 1) :=
  (join .beta
    (join .delta
      ⟨(leaf (first 35)), by decide +kernel⟩
      (join .beta
        (join .delta
          ⟨(leaf (first 35)), by decide +kernel⟩
          (join .beta
            (join .delta
              (join .beta
                ⟨(leaf det), by decide +kernel⟩
                (join .delta
                  ⟨(leaf det), by decide +kernel⟩
                  (join .beta
                    ⟨(leaf det), by decide +kernel⟩
                    (join .delta
                      ⟨(split beta (leaf det) (split delta (leaf det) (leaf det))), by decide +kernel⟩
                      (join .beta
                        ⟨(split delta
                           (leaf det)
                           (split beta (leaf det) (split delta (leaf det) (leaf det)))), by decide +kernel⟩
                        (join .delta
                          ⟨(split beta
                             (leaf det)
                             (split delta
                               (leaf det)
                               (split beta (leaf det) (split delta (leaf det) (leaf det))))), by decide +kernel⟩
                          ⟨(split beta
                             (split delta
                               (leaf det)
                               (split beta
                                 (leaf det)
                                 (split delta (leaf det) (leaf (first 30)))))
                             (split delta
                               (split beta
                                 (split delta (leaf det) (leaf (first 30)))
                                 (split delta (leaf (first 30)) (leaf (first 30))))
                               (leaf (first 30)))), by decide +kernel⟩))))))
              (join .beta
                (join .delta
                  ⟨(split beta
                     (leaf det)
                     (split delta
                       (leaf det)
                       (split beta
                         (leaf det)
                         (split delta
                           (leaf det)
                           (split beta (leaf det) (split delta (leaf det) (leaf (first 25)))))))), by decide +kernel⟩
                  (join .beta
                    ⟨(split delta
                       (split beta
                         (leaf det)
                         (split delta
                           (leaf det)
                           (split beta (leaf det) (split delta (leaf det) (leaf impossible)))))
                       (split beta
                         (split delta (leaf det) (leaf impossible))
                         (leaf impossible))), by decide +kernel⟩
                    ⟨(split delta
                       (split beta
                         (split delta
                           (split beta (leaf det) (split delta (leaf det) (leaf impossible)))
                           (leaf impossible))
                         (split delta
                           (split beta
                             (split delta (leaf det) (leaf impossible))
                             (leaf impossible))
                           (leaf impossible)))
                       (leaf impossible)), by decide +kernel⟩))
                (join .delta
                  (join .beta
                    (join .delta
                      ⟨(split beta
                         (leaf det)
                         (split delta
                           (leaf det)
                           (split beta
                             (split delta (leaf det) (leaf det))
                             (split delta (leaf det) (leaf (first 25)))))), by decide +kernel⟩
                      ⟨(split beta
                         (split delta
                           (split beta (leaf det) (split delta (leaf det) (leaf (first 25))))
                           (split beta
                             (split delta (leaf (first 25)) (leaf impossible))
                             (leaf impossible)))
                         (split delta
                           (split beta
                             (split delta (leaf (first 25)) (leaf impossible))
                             (leaf impossible))
                           (leaf impossible))), by decide +kernel⟩)
                    (join .delta
                      (join .beta
                        ⟨(split delta
                           (split beta
                             (split delta
                               (leaf det)
                               (split beta (leaf det) (split delta (leaf det) (leaf det))))
                             (split delta
                               (split beta (leaf det) (split delta (leaf det) (leaf det)))
                               (leaf (first 25))))
                           (split beta
                             (split delta (leaf (first 25)) (leaf impossible))
                             (leaf (first 30)))), by decide +kernel⟩
                        ⟨(split delta
                           (split beta
                             (split delta (leaf (first 30)) (leaf (first 35)))
                             (leaf (first 30)))
                           (leaf impossible)), by decide +kernel⟩)
                      ⟨(leaf impossible), by decide +kernel⟩))
                  ⟨(leaf impossible), by decide +kernel⟩)))
            (join .delta
              (join .beta
                (join .delta
                  ⟨(split beta
                     (leaf (first 30))
                     (split delta
                       (leaf (first 35))
                       (split beta
                         (split delta
                           (leaf (first 35))
                           (split beta (leaf (first 30)) (leaf (first 30))))
                         (split delta
                           (leaf (first 35))
                           (split beta
                             (split delta (leaf (first 35)) (leaf (first 35)))
                             (leaf (first 35))))))), by decide +kernel⟩
                  (join .beta
                    (join .delta
                      (join .beta
                        (join .delta
                          ⟨(split beta (leaf det) (split delta (leaf det) (leaf det))), by decide +kernel⟩
                          ⟨(split beta
                             (split delta (leaf det) (leaf det))
                             (split delta
                               (split beta (leaf det) (split delta (leaf det) (leaf det)))
                               (split beta
                                 (split delta (leaf det) (split beta (leaf det) (leaf det)))
                                 (split delta
                                   (split beta (leaf det) (split delta (leaf det) (leaf det)))
                                   (leaf (first 30)))))), by decide +kernel⟩)
                        (join .delta
                          (join .beta
                            ⟨(split delta
                               (leaf (first 30))
                               (split beta
                                 (split delta (leaf det) (leaf det))
                                 (split delta
                                   (split beta (leaf det) (leaf det))
                                   (split beta
                                     (leaf det)
                                     (split delta (leaf det) (leaf (first 30))))))), by decide +kernel⟩
                            (join .delta
                              ⟨(split beta
                                 (leaf (first 30))
                                 (split delta
                                   (leaf (first 30))
                                   (split beta
                                     (split delta (leaf (first 30)) (leaf (first 30)))
                                     (split delta (leaf (first 30)) (leaf (first 30)))))), by decide +kernel⟩
                              ⟨(split beta
                                 (split delta
                                   (split beta
                                     (split delta
                                       (leaf det)
                                       (split beta (leaf det) (leaf (first 30))))
                                     (split delta
                                       (split beta (leaf det) (leaf (first 30)))
                                       (leaf (first 30))))
                                   (split beta
                                     (split delta (leaf (first 30)) (leaf (first 30)))
                                     (leaf (first 30))))
                                 (split delta (leaf (first 30)) (leaf (first 30)))), by decide +kernel⟩))
                          (join .beta
                            (join .delta
                              ⟨(split beta
                                 (split delta
                                   (split beta (leaf det) (split delta (leaf det) (leaf det)))
                                   (split beta
                                     (split delta (leaf det) (leaf det))
                                     (leaf (first 30))))
                                 (split delta
                                   (split beta
                                     (split delta (leaf det) (leaf (first 30)))
                                     (leaf (first 30)))
                                   (leaf (first 30)))), by decide +kernel⟩
                              ⟨(split beta
                                 (split delta (leaf (first 30)) (leaf (first 30)))
                                 (leaf (first 30))), by decide +kernel⟩)
                            ⟨(split delta (leaf (first 30)) (leaf (first 35))), by decide +kernel⟩)))
                      (join .beta
                        (join .delta
                          ⟨(split beta
                             (split delta
                               (split beta
                                 (leaf det)
                                 (split delta (leaf det) (split beta (leaf det) (leaf det))))
                               (split beta
                                 (split delta (leaf det) (leaf (first 30)))
                                 (leaf (first 30))))
                             (split delta
                               (split beta
                                 (split delta
                                   (split beta (leaf det) (leaf (first 30)))
                                   (leaf (first 30)))
                                 (leaf (first 30)))
                               (leaf (first 30)))), by decide +kernel⟩
                          ⟨(split beta
                             (split delta (leaf (first 30)) (leaf (first 35)))
                             (leaf (first 35))), by decide +kernel⟩)
                        ⟨(split delta (leaf (first 30)) (leaf impossible)), by decide +kernel⟩))
                    ⟨(split delta
                       (split beta
                         (split delta
                           (split beta
                             (split delta
                               (split beta
                                 (split delta (leaf (first 30)) (leaf (first 30)))
                                 (split delta (leaf (first 30)) (leaf (first 35))))
                               (leaf (first 30)))
                             (split delta (leaf (first 35)) (leaf (first 35))))
                           (leaf (first 30)))
                         (split delta (leaf (first 35)) (leaf impossible)))
                       (leaf (first 35))), by decide +kernel⟩))
                ⟨(split delta
                   (split beta
                     (split delta
                       (leaf (first 35))
                       (split beta
                         (split delta (leaf (first 35)) (leaf (first 35)))
                         (leaf (first 35))))
                     (split delta (leaf (first 35)) (leaf (first 35))))
                   (split beta
                     (split delta (leaf (first 35)) (leaf impossible))
                     (leaf impossible))), by decide +kernel⟩)
              ⟨(split beta
                 (split delta
                   (split beta
                     (split delta (leaf impossible) (leaf impossible))
                     (leaf impossible))
                   (leaf impossible))
                 (leaf impossible)), by decide +kernel⟩)))
        ⟨(split delta
           (split beta
             (split delta
               (leaf (first 35))
               (split beta
                 (leaf (first 35))
                 (split delta (leaf (first 35)) (leaf (first 35)))))
             (split delta (leaf (first 35)) (leaf (first 35))))
           (split beta
             (split delta
               (split beta
                 (split delta (leaf (first 35)) (leaf impossible))
                 (leaf impossible))
               (leaf impossible))
             (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf (first 35))
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t7v3 : Checked 7 3 (initial 7 3) :=
  ⟨(split beta (split delta (leaf (first 35)) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t7v5 : Checked 7 5 (initial 7 5) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t7v7 : Checked 7 7 (initial 7 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t8v0 : Checked 8 0 (initial 8 0) :=
  (join .beta
    (join .delta
      ⟨(leaf (first 35)), by decide +kernel⟩
      (join .beta
        (join .delta
          ⟨(leaf (first 35)), by decide +kernel⟩
          (join .beta
            (join .delta
              ⟨(split beta
                 (leaf det)
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf det))))), by decide +kernel⟩
              (join .beta
                (join .delta
                  ⟨(leaf det), by decide +kernel⟩
                  (join .beta
                    ⟨(split delta
                       (leaf det)
                       (split beta
                         (split delta
                           (leaf det)
                           (split beta
                             (split delta (leaf det) (leaf impossible))
                             (leaf impossible)))
                         (split delta
                           (split beta (leaf det) (leaf impossible))
                           (leaf impossible)))), by decide +kernel⟩
                    ⟨(split delta
                       (split beta
                         (split delta
                           (leaf det)
                           (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                         (split delta
                           (split beta (leaf det) (split delta (leaf det) (leaf impossible)))
                           (leaf impossible)))
                       (leaf impossible)), by decide +kernel⟩))
                (join .delta
                  (join .beta
                    ⟨(split delta
                       (leaf det)
                       (split beta
                         (split delta
                           (leaf det)
                           (split beta (leaf det) (split delta (leaf det) (leaf det))))
                         (split delta
                           (split beta (leaf det) (leaf det))
                           (split beta
                             (split delta (leaf det) (leaf impossible))
                             (leaf impossible))))), by decide +kernel⟩
                    (join .delta
                      ⟨(split beta
                         (split delta (leaf det) (split beta (leaf det) (leaf det)))
                         (split delta
                           (split beta (leaf det) (leaf det))
                           (split beta
                             (split delta
                               (leaf det)
                               (split beta (leaf det) (leaf impossible)))
                             (split delta
                               (split beta (leaf det) (leaf det))
                               (leaf impossible))))), by decide +kernel⟩
                      ⟨(split beta
                         (split delta
                           (split beta
                             (split delta (leaf det) (leaf impossible))
                             (split delta (leaf det) (leaf impossible)))
                           (leaf impossible))
                         (leaf impossible)), by decide +kernel⟩))
                  ⟨(split beta
                     (split delta
                       (split beta
                         (split delta
                           (split beta
                             (split delta (leaf det) (leaf impossible))
                             (leaf impossible))
                           (leaf impossible))
                         (leaf impossible))
                       (leaf impossible))
                     (leaf impossible)), by decide +kernel⟩)))
            (join .delta
              (join .beta
                (join .delta
                  ⟨(leaf (first 35)), by decide +kernel⟩
                  (join .beta
                    (join .delta
                      ⟨(leaf det), by decide +kernel⟩
                      (join .beta
                        ⟨(split delta (leaf det) (split beta (leaf det) (leaf det))), by decide +kernel⟩
                        ⟨(split delta
                           (split beta (leaf det) (leaf det))
                           (split beta
                             (split delta (leaf det) (split beta (leaf det) (leaf det)))
                             (split delta
                               (split beta (leaf det) (leaf det))
                               (split beta
                                 (split delta (leaf det) (leaf impossible))
                                 (leaf impossible))))), by decide +kernel⟩))
                    (join .delta
                      (join .beta
                        ⟨(split delta
                           (leaf det)
                           (split beta (leaf det) (split delta (leaf det) (leaf det)))), by decide +kernel⟩
                        (join .delta
                          ⟨(split beta
                             (leaf det)
                             (split delta (leaf det) (split beta (leaf det) (leaf det)))), by decide +kernel⟩
                          (join .beta
                            ⟨(split delta
                               (leaf det)
                               (split beta (leaf det) (split delta (leaf det) (leaf det)))), by decide +kernel⟩
                            ⟨(split delta
                               (split beta
                                 (split delta (leaf det) (leaf det))
                                 (split delta (leaf det) (split beta (leaf det) (leaf det))))
                               (split beta
                                 (split delta (leaf det) (split beta (leaf det) (leaf det)))
                                 (split delta
                                   (split beta (leaf det) (leaf det))
                                   (leaf impossible)))), by decide +kernel⟩)))
                      (join .beta
                        (join .delta
                          ⟨(split beta
                             (split delta
                               (leaf det)
                               (split beta (leaf det) (split delta (leaf det) (leaf det))))
                             (split delta
                               (split beta (leaf det) (split delta (leaf det) (leaf det)))
                               (split beta
                                 (split delta (leaf det) (leaf impossible))
                                 (split delta (leaf det) (leaf impossible))))), by decide +kernel⟩
                          ⟨(split beta
                             (split delta
                               (split beta
                                 (split delta (leaf det) (leaf impossible))
                                 (leaf impossible))
                               (leaf impossible))
                             (leaf impossible)), by decide +kernel⟩)
                        ⟨(split delta
                           (split beta
                             (split delta
                               (split beta
                                 (split delta (leaf det) (leaf det))
                                 (split delta (leaf det) (leaf impossible)))
                               (leaf impossible))
                             (leaf impossible))
                           (leaf impossible)), by decide +kernel⟩))))
                (join .delta
                  ⟨(split beta
                     (leaf (first 30))
                     (split delta
                       (leaf (first 35))
                       (split beta
                         (split delta
                           (leaf (first 35))
                           (split beta
                             (leaf (first 30))
                             (split delta (leaf (first 30)) (leaf impossible))))
                         (split delta (leaf (first 35)) (leaf impossible))))), by decide +kernel⟩
                  (join .beta
                    (join .delta
                      (join .beta
                        (join .delta
                          (join .beta
                            ⟨(split delta
                               (leaf (first 30))
                               (split beta
                                 (split delta (leaf det) (leaf det))
                                 (split delta
                                   (split beta (leaf det) (leaf det))
                                   (split beta (leaf det) (split delta (leaf det) (leaf det)))))), by decide +kernel⟩
                            (join .delta
                              ⟨(split beta
                                 (leaf (first 30))
                                 (split delta
                                   (leaf (first 30))
                                   (split beta
                                     (leaf (first 30))
                                     (split delta
                                       (leaf (first 30))
                                       (split beta (leaf det) (leaf det)))))), by decide +kernel⟩
                              (join .beta
                                ⟨(split delta
                                   (split beta
                                     (split delta (leaf det) (leaf det))
                                     (split delta (leaf det) (leaf det)))
                                   (split beta
                                     (split delta (leaf det) (leaf det))
                                     (split delta (leaf det) (leaf det)))), by decide +kernel⟩
                                ⟨(split delta
                                   (split beta
                                     (split delta
                                       (split beta (leaf det) (leaf det))
                                       (split beta (leaf det) (leaf det)))
                                     (split delta
                                       (split beta (leaf det) (leaf det))
                                       (split beta (leaf det) (leaf det))))
                                   (split beta
                                     (split delta (leaf det) (leaf impossible))
                                     (leaf impossible))), by decide +kernel⟩)))
                          (join .beta
                            ⟨(split delta
                               (split beta
                                 (split delta
                                   (split beta (leaf det) (leaf det))
                                   (split beta (leaf det) (leaf det)))
                                 (split delta
                                   (split beta
                                     (split delta (leaf det) (leaf det))
                                     (split delta (leaf det) (leaf impossible)))
                                   (leaf impossible)))
                               (leaf impossible)), by decide +kernel⟩
                            ⟨(split delta
                               (split beta
                                 (split delta
                                   (split beta (leaf det) (leaf impossible))
                                   (leaf impossible))
                                 (leaf impossible))
                               (leaf impossible)), by decide +kernel⟩))
                        (join .delta
                          (join .beta
                            (join .delta
                              (join .beta
                                ⟨(split delta
                                   (leaf (first 30))
                                   (split beta
                                     (split delta
                                       (leaf (first 30))
                                       (split beta
                                         (split delta (leaf det) (leaf det))
                                         (split delta (leaf det) (leaf det))))
                                     (split delta
                                       (leaf (first 30))
                                       (split beta
                                         (split delta (leaf det) (leaf det))
                                         (leaf det))))), by decide +kernel⟩
                                ⟨(split delta
                                   (leaf (first 30))
                                   (split beta
                                     (split delta
                                       (split beta
                                         (leaf (first 30))
                                         (split delta (leaf det) (leaf impossible)))
                                       (leaf impossible))
                                     (leaf impossible))), by decide +kernel⟩)
                              ⟨(split beta
                                 (split delta
                                   (split beta
                                     (split delta
                                       (split beta (leaf det) (leaf det))
                                       (leaf impossible))
                                     (leaf impossible))
                                   (leaf impossible))
                                 (leaf impossible)), by decide +kernel⟩)
                            ⟨(split delta
                               (split beta
                                 (split delta
                                   (split beta
                                     (leaf (first 30))
                                     (split delta (leaf (first 30)) (leaf impossible)))
                                   (leaf impossible))
                                 (leaf impossible))
                               (leaf impossible)), by decide +kernel⟩)
                          ⟨(leaf impossible), by decide +kernel⟩))
                      ⟨(leaf impossible), by decide +kernel⟩)
                    ⟨(leaf impossible), by decide +kernel⟩)))
              ⟨(split beta
                 (split delta
                   (split beta
                     (split delta
                       (split beta
                         (split delta
                           (split beta
                             (split delta (leaf det) (split beta (leaf det) (leaf det)))
                             (split delta
                               (split beta (leaf det) (leaf det))
                               (leaf impossible)))
                           (leaf impossible))
                         (leaf impossible))
                       (leaf impossible))
                     (leaf impossible))
                   (leaf impossible))
                 (leaf impossible)), by decide +kernel⟩)))
        ⟨(split delta
           (split beta
             (leaf (first 35))
             (split delta (leaf (first 35)) (split beta (leaf (first 35)) (leaf impossible))))
           (split beta
             (split delta
               (split beta
                 (split delta
                   (split beta
                     (split delta (leaf (first 35)) (leaf impossible))
                     (split delta (leaf (first 35)) (leaf impossible)))
                   (leaf impossible))
                 (leaf impossible))
               (leaf impossible))
             (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf (first 35))
       (split beta
         (split delta
           (split beta (split delta (leaf (first 35)) (leaf impossible)) (leaf impossible))
           (leaf impossible))
         (leaf impossible))), by decide +kernel⟩)

private def t8v2 : Checked 8 2 (initial 8 2) :=
  ⟨(split beta
     (split delta
       (leaf (first 35))
       (split beta
         (split delta
           (leaf (first 35))
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
         (split delta (split beta (leaf impossible) (leaf impossible)) (leaf impossible))))
     (split delta (leaf (first 35)) (leaf impossible))), by decide +kernel⟩

private def t8v4 : Checked 8 4 (initial 8 4) :=
  ⟨(split beta (leaf impossible) (leaf impossible)), by decide +kernel⟩

private def t8v6 : Checked 8 6 (initial 8 6) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t8v8 : Checked 8 8 (initial 8 8) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t9v1 : Checked 9 1 (initial 9 1) :=
  (join .beta
    (join .delta
      ⟨(leaf (first 35)), by decide +kernel⟩
      (join .beta
        (join .delta
          ⟨(leaf (first 35)), by decide +kernel⟩
          (join .beta
            (join .delta
              ⟨(leaf det), by decide +kernel⟩
              (join .beta
                ⟨(split delta
                   (leaf det)
                   (split beta
                     (split delta
                       (leaf det)
                       (split beta
                         (split delta (leaf det) (leaf impossible))
                         (split delta (leaf det) (leaf impossible))))
                     (split delta
                       (split beta (leaf det) (split delta (leaf det) (leaf impossible)))
                       (leaf impossible)))), by decide +kernel⟩
                ⟨(split delta
                   (split beta
                     (split delta (leaf det) (leaf det))
                     (split delta (leaf det) (leaf impossible)))
                   (leaf impossible)), by decide +kernel⟩))
            ⟨(split delta
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf (first 35)) (leaf (first 35))))
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible))), by decide +kernel⟩))
        ⟨(split delta
           (leaf (first 35))
           (split beta
             (split delta
               (split beta
                 (split delta (leaf (first 35)) (leaf impossible))
                 (leaf impossible))
               (leaf impossible))
             (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf (first 35))
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t9v3 : Checked 9 3 (initial 9 3) :=
  ⟨(split beta
     (split delta
       (leaf (first 35))
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)))
     (leaf impossible)), by decide +kernel⟩

private def t9v5 : Checked 9 5 (initial 9 5) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t9v7 : Checked 9 7 (initial 9 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t9v9 : Checked 9 9 (initial 9 9) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t10v0 : Checked 10 0 (initial 10 0) :=
  (join .beta
    (join .delta
      ⟨(leaf (first 35)), by decide +kernel⟩
      (join .beta
        (join .delta
          ⟨(leaf det), by decide +kernel⟩
          (join .beta
            (join .delta
              ⟨(leaf det), by decide +kernel⟩
              (join .beta
                ⟨(split delta
                   (leaf det)
                   (split beta
                     (split delta
                       (leaf det)
                       (split beta
                         (split delta (leaf det) (split beta (leaf det) (leaf impossible)))
                         (split delta (leaf det) (leaf impossible))))
                     (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
                ⟨(split delta
                   (split beta
                     (leaf det)
                     (split delta (leaf det) (split beta (leaf det) (leaf impossible))))
                   (leaf impossible)), by decide +kernel⟩))
            ⟨(split delta
               (split beta
                 (split delta (leaf det) (leaf det))
                 (split delta
                   (leaf det)
                   (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))))
               (split beta
                 (split delta
                   (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))
                   (leaf impossible))
                 (leaf impossible))), by decide +kernel⟩))
        ⟨(split delta
           (leaf (first 35))
           (split beta
             (split delta
               (split beta
                 (split delta (leaf (first 35)) (leaf impossible))
                 (leaf impossible))
               (leaf impossible))
             (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf (first 35))
       (split beta
         (split delta (split beta (leaf (first 35)) (leaf impossible)) (leaf impossible))
         (leaf impossible))), by decide +kernel⟩)

private def t10v2 : Checked 10 2 (initial 10 2) :=
  ⟨(split beta
     (split delta
       (leaf (first 35))
       (split beta
         (split delta
           (leaf det)
           (split beta
             (split delta (leaf det) (leaf impossible))
             (split delta (leaf impossible) (leaf impossible))))
         (split delta (leaf (first 35)) (leaf impossible))))
     (split delta (leaf (first 35)) (leaf impossible))), by decide +kernel⟩

private def t10v4 : Checked 10 4 (initial 10 4) :=
  ⟨(split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t10v6 : Checked 10 6 (initial 10 6) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t10v8 : Checked 10 8 (initial 10 8) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t10v10 : Checked 10 10 (initial 10 10) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t11v1 : Checked 11 1 (initial 11 1) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        (join .delta
          ⟨(leaf det), by decide +kernel⟩
          (join .beta
            ⟨(split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta
                     (split delta
                       (leaf det)
                       (split beta
                         (split delta (leaf det) (split beta (leaf det) (leaf impossible)))
                         (split delta (leaf det) (leaf impossible))))
                     (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
            ⟨(split delta
               (split beta (leaf det) (split delta (leaf det) (leaf impossible)))
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible))), by decide +kernel⟩))
        ⟨(split delta
           (leaf (first 35))
           (split beta (split delta (leaf (first 30)) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf (first 35))
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t11v3 : Checked 11 3 (initial 11 3) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)))
     (split delta (leaf impossible) (leaf impossible))), by decide +kernel⟩

private def t11v5 : Checked 11 5 (initial 11 5) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t11v7 : Checked 11 7 (initial 11 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t11v9 : Checked 11 9 (initial 11 9) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t11v11 : Checked 11 11 (initial 11 11) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t12v0 : Checked 12 0 (initial 12 0) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        (join .delta
          ⟨(leaf det), by decide +kernel⟩
          (join .beta
            ⟨(split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta
                     (split delta
                       (leaf det)
                       (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                     (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
            ⟨(split delta
               (split beta (leaf det) (leaf det))
               (split beta
                 (split delta (split beta (leaf det) (leaf impossible)) (leaf impossible))
                 (leaf impossible))), by decide +kernel⟩))
        ⟨(split delta
           (leaf (first 35))
           (split beta
             (split delta
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))
               (leaf impossible))
             (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf (first 35))
       (split beta (split delta (leaf (first 35)) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t12v2 : Checked 12 2 (initial 12 2) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible)))
             (split delta (leaf impossible) (leaf impossible))))
         (split delta (leaf (first 35)) (leaf impossible))))
     (split delta (leaf (first 35)) (leaf impossible))), by decide +kernel⟩

private def t12v4 : Checked 12 4 (initial 12 4) :=
  ⟨(split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t12v6 : Checked 12 6 (initial 12 6) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t12v8 : Checked 12 8 (initial 12 8) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t12v10 : Checked 12 10 (initial 12 10) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t12v12 : Checked 12 12 (initial 12 12) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t13v1 : Checked 13 1 (initial 13 1) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        (join .delta
          ⟨(leaf det), by decide +kernel⟩
          (join .beta
            ⟨(split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta
                     (split delta
                       (leaf det)
                       (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                     (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
            ⟨(split delta
               (leaf det)
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible))), by decide +kernel⟩))
        ⟨(split delta
           (leaf (first 35))
           (split beta (split delta (leaf (first 35)) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf (first 35))
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t13v3 : Checked 13 3 (initial 13 3) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
     (split delta (leaf impossible) (leaf impossible))), by decide +kernel⟩

private def t13v5 : Checked 13 5 (initial 13 5) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t13v7 : Checked 13 7 (initial 13 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t13v9 : Checked 13 9 (initial 13 9) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t13v11 : Checked 13 11 (initial 13 11) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t13v13 : Checked 13 13 (initial 13 13) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t14v0 : Checked 14 0 (initial 14 0) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        (join .delta
          ⟨(leaf det), by decide +kernel⟩
          (join .beta
            ⟨(split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta
                     (split delta
                       (leaf det)
                       (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                     (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
            ⟨(split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
        ⟨(split delta
           (leaf (first 35))
           (split beta
             (split delta (split beta (leaf det) (leaf impossible)) (leaf impossible))
             (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf (first 35))
       (split beta (split delta (leaf (first 35)) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t14v2 : Checked 14 2 (initial 14 2) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
             (split delta (leaf impossible) (leaf impossible))))
         (split delta (leaf det) (leaf impossible))))
     (split delta (leaf (first 35)) (leaf impossible))), by decide +kernel⟩

private def t14v4 : Checked 14 4 (initial 14 4) :=
  ⟨(split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t14v6 : Checked 14 6 (initial 14 6) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t14v8 : Checked 14 8 (initial 14 8) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t14v10 : Checked 14 10 (initial 14 10) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t14v12 : Checked 14 12 (initial 14 12) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t14v14 : Checked 14 14 (initial 14 14) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t15v1 : Checked 15 1 (initial 15 1) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        (join .delta
          ⟨(leaf det), by decide +kernel⟩
          (join .beta
            ⟨(split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta
                     (split delta
                       (leaf det)
                       (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                     (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
            ⟨(split delta
               (leaf det)
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible))), by decide +kernel⟩))
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf (first 35))
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t15v3 : Checked 15 3 (initial 15 3) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
     (split delta (leaf (first 35)) (leaf impossible))), by decide +kernel⟩

private def t15v5 : Checked 15 5 (initial 15 5) :=
  ⟨(split beta (leaf impossible) (leaf impossible)), by decide +kernel⟩

private def t15v7 : Checked 15 7 (initial 15 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t15v9 : Checked 15 9 (initial 15 9) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t15v11 : Checked 15 11 (initial 15 11) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t15v13 : Checked 15 13 (initial 15 13) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t15v15 : Checked 15 15 (initial 15 15) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t16v0 : Checked 16 0 (initial 16 0) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        (join .delta
          ⟨(leaf det), by decide +kernel⟩
          (join .beta
            ⟨(split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta
                     (split delta
                       (leaf det)
                       (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                     (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
            ⟨(split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf (first 35))
       (split beta (split delta (leaf (first 35)) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t16v2 : Checked 16 2 (initial 16 2) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
             (split delta (leaf det) (leaf impossible))))
         (split delta (leaf det) (leaf impossible))))
     (split delta (leaf (first 35)) (leaf impossible))), by decide +kernel⟩

private def t16v4 : Checked 16 4 (initial 16 4) :=
  ⟨(split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t16v6 : Checked 16 6 (initial 16 6) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t16v8 : Checked 16 8 (initial 16 8) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t16v10 : Checked 16 10 (initial 16 10) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t16v12 : Checked 16 12 (initial 16 12) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t16v14 : Checked 16 14 (initial 16 14) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t16v16 : Checked 16 16 (initial 16 16) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t17v1 : Checked 17 1 (initial 17 1) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        (join .delta
          ⟨(leaf det), by decide +kernel⟩
          (join .beta
            ⟨(split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta
                     (split delta (leaf det) (split beta (leaf det) (leaf det)))
                     (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
            ⟨(split delta
               (leaf det)
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible))), by decide +kernel⟩))
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t17v3 : Checked 17 3 (initial 17 3) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
     (split delta (leaf det) (leaf impossible))), by decide +kernel⟩

private def t17v5 : Checked 17 5 (initial 17 5) :=
  ⟨(split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t17v7 : Checked 17 7 (initial 17 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t17v9 : Checked 17 9 (initial 17 9) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t17v11 : Checked 17 11 (initial 17 11) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t17v13 : Checked 17 13 (initial 17 13) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t17v15 : Checked 17 15 (initial 17 15) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t17v17 : Checked 17 17 (initial 17 17) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t18v0 : Checked 18 0 (initial 18 0) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t18v2 : Checked 18 2 (initial 18 2) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
             (split delta (leaf det) (leaf impossible))))
         (split delta (leaf det) (leaf impossible))))
     (split delta (leaf det) (leaf impossible))), by decide +kernel⟩

private def t18v4 : Checked 18 4 (initial 18 4) :=
  ⟨(split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t18v6 : Checked 18 6 (initial 18 6) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t18v8 : Checked 18 8 (initial 18 8) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t18v10 : Checked 18 10 (initial 18 10) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t18v12 : Checked 18 12 (initial 18 12) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t18v14 : Checked 18 14 (initial 18 14) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t18v16 : Checked 18 16 (initial 18 16) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t18v18 : Checked 18 18 (initial 18 18) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t19v1 : Checked 19 1 (initial 19 1) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t19v3 : Checked 19 3 (initial 19 3) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)))
         (split delta (leaf impossible) (leaf impossible))))
     (split delta (leaf det) (leaf impossible))), by decide +kernel⟩

private def t19v5 : Checked 19 5 (initial 19 5) :=
  ⟨(split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t19v7 : Checked 19 7 (initial 19 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t19v9 : Checked 19 9 (initial 19 9) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t19v11 : Checked 19 11 (initial 19 11) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t19v13 : Checked 19 13 (initial 19 13) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t19v15 : Checked 19 15 (initial 19 15) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t19v17 : Checked 19 17 (initial 19 17) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t19v19 : Checked 19 19 (initial 19 19) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t20v0 : Checked 20 0 (initial 20 0) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t20v2 : Checked 20 2 (initial 20 2) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
             (split delta (leaf det) (leaf impossible))))
         (split delta (leaf det) (leaf impossible))))
     (split delta (leaf det) (leaf impossible))), by decide +kernel⟩

private def t20v4 : Checked 20 4 (initial 20 4) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)))
     (split delta (leaf impossible) (leaf impossible))), by decide +kernel⟩

private def t20v6 : Checked 20 6 (initial 20 6) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t20v8 : Checked 20 8 (initial 20 8) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t20v10 : Checked 20 10 (initial 20 10) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t20v12 : Checked 20 12 (initial 20 12) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t20v14 : Checked 20 14 (initial 20 14) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t20v16 : Checked 20 16 (initial 20 16) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t20v18 : Checked 20 18 (initial 20 18) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t20v20 : Checked 20 20 (initial 20 20) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t21v1 : Checked 21 1 (initial 21 1) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t21v3 : Checked 21 3 (initial 21 3) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)))
         (split delta (leaf impossible) (leaf impossible))))
     (split delta (leaf det) (leaf impossible))), by decide +kernel⟩

private def t21v5 : Checked 21 5 (initial 21 5) :=
  ⟨(split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t21v7 : Checked 21 7 (initial 21 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t21v9 : Checked 21 9 (initial 21 9) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t21v11 : Checked 21 11 (initial 21 11) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t21v13 : Checked 21 13 (initial 21 13) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t21v15 : Checked 21 15 (initial 21 15) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t21v17 : Checked 21 17 (initial 21 17) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t21v19 : Checked 21 19 (initial 21 19) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t21v21 : Checked 21 21 (initial 21 21) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t22v0 : Checked 22 0 (initial 22 0) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t22v2 : Checked 22 2 (initial 22 2) :=
  (join .beta
    ⟨(split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf det) (split beta (leaf det) (leaf impossible)))
                 (split delta (leaf impossible) (leaf impossible))))
             (split delta (leaf det) (leaf impossible))))
         (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
    ⟨(split delta (leaf det) (leaf impossible)), by decide +kernel⟩)

private def t22v4 : Checked 22 4 (initial 22 4) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)))
     (split delta (leaf impossible) (leaf impossible))), by decide +kernel⟩

private def t22v6 : Checked 22 6 (initial 22 6) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t22v8 : Checked 22 8 (initial 22 8) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t22v10 : Checked 22 10 (initial 22 10) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t22v12 : Checked 22 12 (initial 22 12) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t22v14 : Checked 22 14 (initial 22 14) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t22v16 : Checked 22 16 (initial 22 16) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t22v18 : Checked 22 18 (initial 22 18) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t22v20 : Checked 22 20 (initial 22 20) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t22v22 : Checked 22 22 (initial 22 22) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t23v1 : Checked 23 1 (initial 23 1) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t23v3 : Checked 23 3 (initial 23 3) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
         (split delta (leaf impossible) (leaf impossible))))
     (split delta (leaf det) (leaf impossible))), by decide +kernel⟩

private def t23v5 : Checked 23 5 (initial 23 5) :=
  ⟨(split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t23v7 : Checked 23 7 (initial 23 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t23v9 : Checked 23 9 (initial 23 9) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t23v11 : Checked 23 11 (initial 23 11) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t23v13 : Checked 23 13 (initial 23 13) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t23v15 : Checked 23 15 (initial 23 15) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t23v17 : Checked 23 17 (initial 23 17) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t23v19 : Checked 23 19 (initial 23 19) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t23v21 : Checked 23 21 (initial 23 21) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t23v23 : Checked 23 23 (initial 23 23) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t24v0 : Checked 24 0 (initial 24 0) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t24v2 : Checked 24 2 (initial 24 2) :=
  (join .beta
    ⟨(split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf det) (split beta (leaf det) (leaf impossible)))
                 (split delta (leaf impossible) (leaf impossible))))
             (split delta (leaf det) (leaf impossible))))
         (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
    ⟨(split delta (leaf det) (leaf impossible)), by decide +kernel⟩)

private def t24v4 : Checked 24 4 (initial 24 4) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
     (split delta (leaf impossible) (leaf impossible))), by decide +kernel⟩

private def t24v6 : Checked 24 6 (initial 24 6) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t24v8 : Checked 24 8 (initial 24 8) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t24v10 : Checked 24 10 (initial 24 10) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t24v12 : Checked 24 12 (initial 24 12) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t24v14 : Checked 24 14 (initial 24 14) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t24v16 : Checked 24 16 (initial 24 16) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t24v18 : Checked 24 18 (initial 24 18) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t24v20 : Checked 24 20 (initial 24 20) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t24v22 : Checked 24 22 (initial 24 22) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t24v24 : Checked 24 24 (initial 24 24) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t25v1 : Checked 25 1 (initial 25 1) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t25v3 : Checked 25 3 (initial 25 3) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
         (split delta (leaf det) (leaf impossible))))
     (split delta (leaf det) (leaf impossible))), by decide +kernel⟩

private def t25v5 : Checked 25 5 (initial 25 5) :=
  ⟨(split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t25v7 : Checked 25 7 (initial 25 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t25v9 : Checked 25 9 (initial 25 9) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t25v11 : Checked 25 11 (initial 25 11) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t25v13 : Checked 25 13 (initial 25 13) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t25v15 : Checked 25 15 (initial 25 15) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t25v17 : Checked 25 17 (initial 25 17) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t25v19 : Checked 25 19 (initial 25 19) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t25v21 : Checked 25 21 (initial 25 21) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t25v23 : Checked 25 23 (initial 25 23) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t25v25 : Checked 25 25 (initial 25 25) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t26v0 : Checked 26 0 (initial 26 0) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t26v2 : Checked 26 2 (initial 26 2) :=
  (join .beta
    ⟨(split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf det) (split beta (leaf det) (leaf impossible)))
                 (split delta (leaf impossible) (leaf impossible))))
             (split delta (leaf det) (leaf impossible))))
         (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
    ⟨(split delta (leaf det) (leaf impossible)), by decide +kernel⟩)

private def t26v4 : Checked 26 4 (initial 26 4) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
     (split delta (leaf impossible) (leaf impossible))), by decide +kernel⟩

private def t26v6 : Checked 26 6 (initial 26 6) :=
  ⟨(split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t26v8 : Checked 26 8 (initial 26 8) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t26v10 : Checked 26 10 (initial 26 10) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t26v12 : Checked 26 12 (initial 26 12) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t26v14 : Checked 26 14 (initial 26 14) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t26v16 : Checked 26 16 (initial 26 16) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t26v18 : Checked 26 18 (initial 26 18) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t26v20 : Checked 26 20 (initial 26 20) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t26v22 : Checked 26 22 (initial 26 22) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t26v24 : Checked 26 24 (initial 26 24) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t26v26 : Checked 26 26 (initial 26 26) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t27v1 : Checked 27 1 (initial 27 1) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t27v3 : Checked 27 3 (initial 27 3) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
         (split delta (leaf det) (leaf impossible))))
     (split delta (leaf det) (leaf impossible))), by decide +kernel⟩

private def t27v5 : Checked 27 5 (initial 27 5) :=
  ⟨(split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t27v7 : Checked 27 7 (initial 27 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t27v9 : Checked 27 9 (initial 27 9) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t27v11 : Checked 27 11 (initial 27 11) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t27v13 : Checked 27 13 (initial 27 13) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t27v15 : Checked 27 15 (initial 27 15) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t27v17 : Checked 27 17 (initial 27 17) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t27v19 : Checked 27 19 (initial 27 19) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t27v21 : Checked 27 21 (initial 27 21) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t27v23 : Checked 27 23 (initial 27 23) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t27v25 : Checked 27 25 (initial 27 25) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t27v27 : Checked 27 27 (initial 27 27) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t28v0 : Checked 28 0 (initial 28 0) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t28v2 : Checked 28 2 (initial 28 2) :=
  (join .beta
    ⟨(split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf det) (split beta (leaf det) (leaf impossible)))
                 (split delta (leaf det) (leaf impossible))))
             (split delta (leaf det) (leaf impossible))))
         (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
    ⟨(split delta (leaf det) (leaf impossible)), by decide +kernel⟩)

private def t28v4 : Checked 28 4 (initial 28 4) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
     (split delta (leaf det) (leaf impossible))), by decide +kernel⟩

private def t28v6 : Checked 28 6 (initial 28 6) :=
  ⟨(split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t28v8 : Checked 28 8 (initial 28 8) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t28v10 : Checked 28 10 (initial 28 10) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t28v12 : Checked 28 12 (initial 28 12) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t28v14 : Checked 28 14 (initial 28 14) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t28v16 : Checked 28 16 (initial 28 16) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t28v18 : Checked 28 18 (initial 28 18) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t28v20 : Checked 28 20 (initial 28 20) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t28v22 : Checked 28 22 (initial 28 22) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t28v24 : Checked 28 24 (initial 28 24) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t28v26 : Checked 28 26 (initial 28 26) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t28v28 : Checked 28 28 (initial 28 28) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t29v1 : Checked 29 1 (initial 29 1) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t29v3 : Checked 29 3 (initial 29 3) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
         (split delta (leaf det) (leaf impossible))))
     (split delta (leaf det) (leaf impossible))), by decide +kernel⟩

private def t29v5 : Checked 29 5 (initial 29 5) :=
  ⟨(split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t29v7 : Checked 29 7 (initial 29 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t29v9 : Checked 29 9 (initial 29 9) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t29v11 : Checked 29 11 (initial 29 11) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t29v13 : Checked 29 13 (initial 29 13) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t29v15 : Checked 29 15 (initial 29 15) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t29v17 : Checked 29 17 (initial 29 17) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t29v19 : Checked 29 19 (initial 29 19) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t29v21 : Checked 29 21 (initial 29 21) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t29v23 : Checked 29 23 (initial 29 23) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t29v25 : Checked 29 25 (initial 29 25) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t29v27 : Checked 29 27 (initial 29 27) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t29v29 : Checked 29 29 (initial 29 29) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t30v0 : Checked 30 0 (initial 30 0) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t30v2 : Checked 30 2 (initial 30 2) :=
  (join .beta
    ⟨(split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf det) (split beta (leaf det) (leaf impossible)))
                 (split delta (leaf det) (leaf impossible))))
             (split delta (leaf det) (leaf impossible))))
         (split delta (leaf det) (leaf impossible)))), by decide +kernel⟩
    ⟨(split delta (leaf det) (leaf impossible)), by decide +kernel⟩)

private def t30v4 : Checked 30 4 (initial 30 4) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
     (split delta (leaf det) (leaf impossible))), by decide +kernel⟩

private def t30v6 : Checked 30 6 (initial 30 6) :=
  ⟨(split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t30v8 : Checked 30 8 (initial 30 8) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t30v10 : Checked 30 10 (initial 30 10) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t30v12 : Checked 30 12 (initial 30 12) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t30v14 : Checked 30 14 (initial 30 14) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t30v16 : Checked 30 16 (initial 30 16) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t30v18 : Checked 30 18 (initial 30 18) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t30v20 : Checked 30 20 (initial 30 20) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t30v22 : Checked 30 22 (initial 30 22) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t30v24 : Checked 30 24 (initial 30 24) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t30v26 : Checked 30 26 (initial 30 26) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t30v28 : Checked 30 28 (initial 30 28) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t30v30 : Checked 30 30 (initial 30 30) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v1 : Checked 31 1 (initial 31 1) :=
  (join .beta
    (join .delta
      ⟨(leaf det), by decide +kernel⟩
      (join .beta
        ⟨(split delta
           (leaf det)
           (split beta
             (split delta
               (leaf det)
               (split beta
                 (split delta
                   (leaf det)
                   (split beta (leaf det) (split delta (leaf det) (leaf impossible))))
                 (split delta (leaf det) (leaf impossible))))
             (split delta
               (leaf det)
               (split beta
                 (split delta (leaf impossible) (leaf impossible))
                 (leaf impossible))))), by decide +kernel⟩
        ⟨(split delta
           (leaf det)
           (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩))
    ⟨(split delta
       (leaf det)
       (split beta (split delta (leaf impossible) (leaf impossible)) (leaf impossible))), by decide +kernel⟩)

private def t31v3 : Checked 31 3 (initial 31 3) :=
  ⟨(split beta
     (split delta
       (leaf det)
       (split beta
         (split delta
           (leaf det)
           (split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)))
         (split delta (leaf det) (leaf impossible))))
     (split delta (leaf det) (leaf impossible))), by decide +kernel⟩

private def t31v5 : Checked 31 5 (initial 31 5) :=
  ⟨(split beta (split delta (leaf det) (leaf impossible)) (leaf impossible)), by decide +kernel⟩

private def t31v7 : Checked 31 7 (initial 31 7) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v9 : Checked 31 9 (initial 31 9) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v11 : Checked 31 11 (initial 31 11) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v13 : Checked 31 13 (initial 31 13) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v15 : Checked 31 15 (initial 31 15) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v17 : Checked 31 17 (initial 31 17) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v19 : Checked 31 19 (initial 31 19) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v21 : Checked 31 21 (initial 31 21) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v23 : Checked 31 23 (initial 31 23) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v25 : Checked 31 25 (initial 31 25) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v27 : Checked 31 27 (initial 31 27) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v29 : Checked 31 29 (initial 31 29) :=
  ⟨(leaf impossible), by decide +kernel⟩

private def t31v31 : Checked 31 31 (initial 31 31) :=
  ⟨(leaf impossible), by decide +kernel⟩

def certificates : List Row := [
  ⟨6, 0, t6v0⟩,
  ⟨6, 2, t6v2⟩,
  ⟨6, 4, t6v4⟩,
  ⟨6, 6, t6v6⟩,
  ⟨7, 1, t7v1⟩,
  ⟨7, 3, t7v3⟩,
  ⟨7, 5, t7v5⟩,
  ⟨7, 7, t7v7⟩,
  ⟨8, 0, t8v0⟩,
  ⟨8, 2, t8v2⟩,
  ⟨8, 4, t8v4⟩,
  ⟨8, 6, t8v6⟩,
  ⟨8, 8, t8v8⟩,
  ⟨9, 1, t9v1⟩,
  ⟨9, 3, t9v3⟩,
  ⟨9, 5, t9v5⟩,
  ⟨9, 7, t9v7⟩,
  ⟨9, 9, t9v9⟩,
  ⟨10, 0, t10v0⟩,
  ⟨10, 2, t10v2⟩,
  ⟨10, 4, t10v4⟩,
  ⟨10, 6, t10v6⟩,
  ⟨10, 8, t10v8⟩,
  ⟨10, 10, t10v10⟩,
  ⟨11, 1, t11v1⟩,
  ⟨11, 3, t11v3⟩,
  ⟨11, 5, t11v5⟩,
  ⟨11, 7, t11v7⟩,
  ⟨11, 9, t11v9⟩,
  ⟨11, 11, t11v11⟩,
  ⟨12, 0, t12v0⟩,
  ⟨12, 2, t12v2⟩,
  ⟨12, 4, t12v4⟩,
  ⟨12, 6, t12v6⟩,
  ⟨12, 8, t12v8⟩,
  ⟨12, 10, t12v10⟩,
  ⟨12, 12, t12v12⟩,
  ⟨13, 1, t13v1⟩,
  ⟨13, 3, t13v3⟩,
  ⟨13, 5, t13v5⟩,
  ⟨13, 7, t13v7⟩,
  ⟨13, 9, t13v9⟩,
  ⟨13, 11, t13v11⟩,
  ⟨13, 13, t13v13⟩,
  ⟨14, 0, t14v0⟩,
  ⟨14, 2, t14v2⟩,
  ⟨14, 4, t14v4⟩,
  ⟨14, 6, t14v6⟩,
  ⟨14, 8, t14v8⟩,
  ⟨14, 10, t14v10⟩,
  ⟨14, 12, t14v12⟩,
  ⟨14, 14, t14v14⟩,
  ⟨15, 1, t15v1⟩,
  ⟨15, 3, t15v3⟩,
  ⟨15, 5, t15v5⟩,
  ⟨15, 7, t15v7⟩,
  ⟨15, 9, t15v9⟩,
  ⟨15, 11, t15v11⟩,
  ⟨15, 13, t15v13⟩,
  ⟨15, 15, t15v15⟩,
  ⟨16, 0, t16v0⟩,
  ⟨16, 2, t16v2⟩,
  ⟨16, 4, t16v4⟩,
  ⟨16, 6, t16v6⟩,
  ⟨16, 8, t16v8⟩,
  ⟨16, 10, t16v10⟩,
  ⟨16, 12, t16v12⟩,
  ⟨16, 14, t16v14⟩,
  ⟨16, 16, t16v16⟩,
  ⟨17, 1, t17v1⟩,
  ⟨17, 3, t17v3⟩,
  ⟨17, 5, t17v5⟩,
  ⟨17, 7, t17v7⟩,
  ⟨17, 9, t17v9⟩,
  ⟨17, 11, t17v11⟩,
  ⟨17, 13, t17v13⟩,
  ⟨17, 15, t17v15⟩,
  ⟨17, 17, t17v17⟩,
  ⟨18, 0, t18v0⟩,
  ⟨18, 2, t18v2⟩,
  ⟨18, 4, t18v4⟩,
  ⟨18, 6, t18v6⟩,
  ⟨18, 8, t18v8⟩,
  ⟨18, 10, t18v10⟩,
  ⟨18, 12, t18v12⟩,
  ⟨18, 14, t18v14⟩,
  ⟨18, 16, t18v16⟩,
  ⟨18, 18, t18v18⟩,
  ⟨19, 1, t19v1⟩,
  ⟨19, 3, t19v3⟩,
  ⟨19, 5, t19v5⟩,
  ⟨19, 7, t19v7⟩,
  ⟨19, 9, t19v9⟩,
  ⟨19, 11, t19v11⟩,
  ⟨19, 13, t19v13⟩,
  ⟨19, 15, t19v15⟩,
  ⟨19, 17, t19v17⟩,
  ⟨19, 19, t19v19⟩,
  ⟨20, 0, t20v0⟩,
  ⟨20, 2, t20v2⟩,
  ⟨20, 4, t20v4⟩,
  ⟨20, 6, t20v6⟩,
  ⟨20, 8, t20v8⟩,
  ⟨20, 10, t20v10⟩,
  ⟨20, 12, t20v12⟩,
  ⟨20, 14, t20v14⟩,
  ⟨20, 16, t20v16⟩,
  ⟨20, 18, t20v18⟩,
  ⟨20, 20, t20v20⟩,
  ⟨21, 1, t21v1⟩,
  ⟨21, 3, t21v3⟩,
  ⟨21, 5, t21v5⟩,
  ⟨21, 7, t21v7⟩,
  ⟨21, 9, t21v9⟩,
  ⟨21, 11, t21v11⟩,
  ⟨21, 13, t21v13⟩,
  ⟨21, 15, t21v15⟩,
  ⟨21, 17, t21v17⟩,
  ⟨21, 19, t21v19⟩,
  ⟨21, 21, t21v21⟩,
  ⟨22, 0, t22v0⟩,
  ⟨22, 2, t22v2⟩,
  ⟨22, 4, t22v4⟩,
  ⟨22, 6, t22v6⟩,
  ⟨22, 8, t22v8⟩,
  ⟨22, 10, t22v10⟩,
  ⟨22, 12, t22v12⟩,
  ⟨22, 14, t22v14⟩,
  ⟨22, 16, t22v16⟩,
  ⟨22, 18, t22v18⟩,
  ⟨22, 20, t22v20⟩,
  ⟨22, 22, t22v22⟩,
  ⟨23, 1, t23v1⟩,
  ⟨23, 3, t23v3⟩,
  ⟨23, 5, t23v5⟩,
  ⟨23, 7, t23v7⟩,
  ⟨23, 9, t23v9⟩,
  ⟨23, 11, t23v11⟩,
  ⟨23, 13, t23v13⟩,
  ⟨23, 15, t23v15⟩,
  ⟨23, 17, t23v17⟩,
  ⟨23, 19, t23v19⟩,
  ⟨23, 21, t23v21⟩,
  ⟨23, 23, t23v23⟩,
  ⟨24, 0, t24v0⟩,
  ⟨24, 2, t24v2⟩,
  ⟨24, 4, t24v4⟩,
  ⟨24, 6, t24v6⟩,
  ⟨24, 8, t24v8⟩,
  ⟨24, 10, t24v10⟩,
  ⟨24, 12, t24v12⟩,
  ⟨24, 14, t24v14⟩,
  ⟨24, 16, t24v16⟩,
  ⟨24, 18, t24v18⟩,
  ⟨24, 20, t24v20⟩,
  ⟨24, 22, t24v22⟩,
  ⟨24, 24, t24v24⟩,
  ⟨25, 1, t25v1⟩,
  ⟨25, 3, t25v3⟩,
  ⟨25, 5, t25v5⟩,
  ⟨25, 7, t25v7⟩,
  ⟨25, 9, t25v9⟩,
  ⟨25, 11, t25v11⟩,
  ⟨25, 13, t25v13⟩,
  ⟨25, 15, t25v15⟩,
  ⟨25, 17, t25v17⟩,
  ⟨25, 19, t25v19⟩,
  ⟨25, 21, t25v21⟩,
  ⟨25, 23, t25v23⟩,
  ⟨25, 25, t25v25⟩,
  ⟨26, 0, t26v0⟩,
  ⟨26, 2, t26v2⟩,
  ⟨26, 4, t26v4⟩,
  ⟨26, 6, t26v6⟩,
  ⟨26, 8, t26v8⟩,
  ⟨26, 10, t26v10⟩,
  ⟨26, 12, t26v12⟩,
  ⟨26, 14, t26v14⟩,
  ⟨26, 16, t26v16⟩,
  ⟨26, 18, t26v18⟩,
  ⟨26, 20, t26v20⟩,
  ⟨26, 22, t26v22⟩,
  ⟨26, 24, t26v24⟩,
  ⟨26, 26, t26v26⟩,
  ⟨27, 1, t27v1⟩,
  ⟨27, 3, t27v3⟩,
  ⟨27, 5, t27v5⟩,
  ⟨27, 7, t27v7⟩,
  ⟨27, 9, t27v9⟩,
  ⟨27, 11, t27v11⟩,
  ⟨27, 13, t27v13⟩,
  ⟨27, 15, t27v15⟩,
  ⟨27, 17, t27v17⟩,
  ⟨27, 19, t27v19⟩,
  ⟨27, 21, t27v21⟩,
  ⟨27, 23, t27v23⟩,
  ⟨27, 25, t27v25⟩,
  ⟨27, 27, t27v27⟩,
  ⟨28, 0, t28v0⟩,
  ⟨28, 2, t28v2⟩,
  ⟨28, 4, t28v4⟩,
  ⟨28, 6, t28v6⟩,
  ⟨28, 8, t28v8⟩,
  ⟨28, 10, t28v10⟩,
  ⟨28, 12, t28v12⟩,
  ⟨28, 14, t28v14⟩,
  ⟨28, 16, t28v16⟩,
  ⟨28, 18, t28v18⟩,
  ⟨28, 20, t28v20⟩,
  ⟨28, 22, t28v22⟩,
  ⟨28, 24, t28v24⟩,
  ⟨28, 26, t28v26⟩,
  ⟨28, 28, t28v28⟩,
  ⟨29, 1, t29v1⟩,
  ⟨29, 3, t29v3⟩,
  ⟨29, 5, t29v5⟩,
  ⟨29, 7, t29v7⟩,
  ⟨29, 9, t29v9⟩,
  ⟨29, 11, t29v11⟩,
  ⟨29, 13, t29v13⟩,
  ⟨29, 15, t29v15⟩,
  ⟨29, 17, t29v17⟩,
  ⟨29, 19, t29v19⟩,
  ⟨29, 21, t29v21⟩,
  ⟨29, 23, t29v23⟩,
  ⟨29, 25, t29v25⟩,
  ⟨29, 27, t29v27⟩,
  ⟨29, 29, t29v29⟩,
  ⟨30, 0, t30v0⟩,
  ⟨30, 2, t30v2⟩,
  ⟨30, 4, t30v4⟩,
  ⟨30, 6, t30v6⟩,
  ⟨30, 8, t30v8⟩,
  ⟨30, 10, t30v10⟩,
  ⟨30, 12, t30v12⟩,
  ⟨30, 14, t30v14⟩,
  ⟨30, 16, t30v16⟩,
  ⟨30, 18, t30v18⟩,
  ⟨30, 20, t30v20⟩,
  ⟨30, 22, t30v22⟩,
  ⟨30, 24, t30v24⟩,
  ⟨30, 26, t30v26⟩,
  ⟨30, 28, t30v28⟩,
  ⟨30, 30, t30v30⟩,
  ⟨31, 1, t31v1⟩,
  ⟨31, 3, t31v3⟩,
  ⟨31, 5, t31v5⟩,
  ⟨31, 7, t31v7⟩,
  ⟨31, 9, t31v9⟩,
  ⟨31, 11, t31v11⟩,
  ⟨31, 13, t31v13⟩,
  ⟨31, 15, t31v15⟩,
  ⟨31, 17, t31v17⟩,
  ⟨31, 19, t31v19⟩,
  ⟨31, 21, t31v21⟩,
  ⟨31, 23, t31v23⟩,
  ⟨31, 25, t31v25⟩,
  ⟨31, 27, t31v27⟩,
  ⟨31, 29, t31v29⟩,
  ⟨31, 31, t31v31⟩]

end PPT.Finite
