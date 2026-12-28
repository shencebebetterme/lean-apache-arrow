-- Score every model on the same question. A split-local row alone is
-- ambiguous. The caller verifies key uniqueness and coverage before joining.
WITH decisions AS (
    SELECT b.lane, a.model, a.sample_id, a.split, a.split_row, a.choices, a.gold,
           a.position AS baseline_file_row, b.position AS candidate_file_row,
           a.prediction AS baseline, b.prediction AS candidate,
           CASE WHEN a.prediction = a.gold AND b.prediction = a.gold THEN 'retained'
                WHEN a.prediction = a.gold THEN 'loss'
                WHEN b.prediction = a.gold THEN 'gain'
                WHEN a.prediction = b.prediction THEN 'missed'
                ELSE 'replacement' END AS event
    FROM scores AS a
    JOIN scores AS b USING (model, sample_id, split, split_row, choices, gold)
    WHERE a.lane = 0 AND b.lane > 0
), questions AS (
    SELECT lane, sample_id, split, split_row, choices, gold,
           list(baseline ORDER BY model) AS baseline,
           list(candidate ORDER BY model) AS candidate,
           list(event ORDER BY model) AS events,
           list(baseline_file_row ORDER BY model) AS baseline_file_rows,
           list(candidate_file_row ORDER BY model) AS candidate_file_rows,
           count(*) FILTER (WHERE baseline <> candidate) AS changed,
           bool_or(event = 'gain') AND bool_or(event = 'loss') AS opposite,
           count(DISTINCT baseline) = 1 AS baseline_unanimous,
           count(DISTINCT candidate) = 1 AS candidate_unanimous
    FROM decisions
    GROUP BY lane, sample_id, split, split_row, choices, gold
)
SELECT *, changed BETWEEN 1 AND len(events) - 1 AS mixed,
       CASE WHEN baseline_unanimous AND candidate_unanimous THEN
                CASE WHEN changed = 0 THEN 'same_choice' ELSE 'new_choice' END
            WHEN baseline_unanimous THEN 'split'
            WHEN candidate_unanimous THEN 'converged'
            ELSE 'neither' END AS agreement
FROM questions
ORDER BY lane, split, split_row
