"""
test_simulation.py

Unit tests verifying that the Python synthetic simulation reproduces all
Lean 4.37.1 internal algebraic invariants on concrete parameter grids.
"""

import unittest
from scripts.simulate_epistemic_resilience import Params, simulate_trajectory, step, default_scenarios


class TestEpistemicResilienceSimulation(unittest.TestCase):
    def test_boundedness(self) -> None:
        for _, p in default_scenarios().items():
            for b0 in (0, 150, 320, 750, 1000):
                traj = simulate_trajectory(p, b0=b0, horizon=50)
                self.assertTrue(all(0 <= b <= p.S for b in traj))

    def test_monotonicity_in_initial_state(self) -> None:
        for _, p in default_scenarios().items():
            t1 = simulate_trajectory(p, b0=200, horizon=30)
            t2 = simulate_trajectory(p, b0=500, horizon=30)
            self.assertTrue(all(a <= b for a, b in zip(t1, t2)))

    def test_backfire_never_improves(self) -> None:
        p_base = Params(S=1000, exp=45, anx=30, backfire=25, cred=40, fals=25)
        p_neutral = Params(S=1000, exp=45, anx=30, backfire=0, cred=40, fals=25)
        for b in range(0, 1001, 50):
            self.assertLessEqual(step(p_neutral, b), step(p_base, b))

    def test_safe_invariance_under_resilience(self) -> None:
        p = Params(S=1000, exp=40, anx=25, backfire=0, cred=45, fals=35)
        self.assertTrue(p.is_resilient)
        tau = 350
        traj = simulate_trajectory(p, b0=320, horizon=60)
        self.assertTrue(all(b <= tau for b in traj))
        # Non-increasing
        self.assertTrue(all(traj[i + 1] <= traj[i] for i in range(len(traj) - 1)))

    def test_finite_time_absorption_strict(self) -> None:
        p = Params(S=1000, exp=40, anx=25, backfire=0, cred=45, fals=35)
        self.assertTrue(p.is_strictly_resilient)
        traj = simulate_trajectory(p, b0=400, horizon=400)
        self.assertEqual(traj[-1], 0)

    def test_policy_dominance(self) -> None:
        sc = default_scenarios()
        t_backfire = simulate_trajectory(sc["S2: Partisan / Backfire Official Response"], 320, 24)
        t_neutral = simulate_trajectory(sc["S3: Procedural Neutrality Only"], 320, 24)
        t_pkg = simulate_trajectory(sc["S4: Defensive Resilience Package"], 320, 24)
        self.assertTrue(all(n <= b for n, b in zip(t_neutral, t_backfire)))
        self.assertTrue(all(k <= n for k, n in zip(t_pkg, t_neutral)))


if __name__ == "__main__":
    unittest.main()
