-- Restore the peer set of each request before another inference. An inner
-- join alone can drop exactly the unplanned requests we want to detect.
WITH schedule AS (
    SELECT w.sample_id, p.sample_id AS planned_id, p.batch_id, p.slot,
           count(*) OVER (PARTITION BY w.sample_id) AS copies,
           count(*) OVER (PARTITION BY p.batch_id) AS batch_size,
           count(*) OVER (PARTITION BY p.batch_id, p.slot) AS at_slot
    FROM worker_requests AS w
    FULL OUTER JOIN original_plan AS p USING (sample_id)
)
-- This measured control used eight slots, reversed within each call.
-- Assign fresh call IDs. Carry no old output into the scheduling table.
SELECT CASE
           WHEN sample_id IS NULL OR planned_id IS NULL OR copies <> 1
               THEN error('expected identical unique non-null sample IDs')
           WHEN batch_id IS NULL OR batch_size <> 8 OR at_slot <> 1
                OR slot IS NULL OR slot NOT BETWEEN 0 AND 7
               THEN error('each original batch requires slots 0 through 7')
           ELSE sample_id
       END AS sample_id,
       (batch_id + 10000)::INTEGER AS batch_id,
       (7 - slot)::TINYINT AS slot
FROM schedule
ORDER BY batch_id, slot
