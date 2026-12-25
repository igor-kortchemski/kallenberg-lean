// Filter of the list of results, by text and by coverage.
const text = document.getElementById("filter-text");
const status = document.getElementById("filter-status");
const count = document.getElementById("filter-count");
const results = [...document.querySelectorAll("article.result")].map((element) => ({
  element,
  number: element.id.toLowerCase(),
  words: element.textContent.replaceAll("\u200b", "").toLowerCase(),
}));

function apply() {
  const query = text.value.trim().toLowerCase();
  const isNumber = /^(a?\d+\.?\d*)$/.test(query);
  let shown = 0;
  for (const { element, number, words } of results) {
    const match = !query || (isNumber
      ? number === query || (!/\.\d/.test(query) && number.startsWith(query.replace(/\.$/, "") + "."))
      : query.split(/\s+/).every((word) => words.includes(word)));
    const visible = match && (!status.value || element.dataset.status === status.value);
    element.hidden = !visible;
    if (visible) shown += 1;
  }
  for (const chapter of document.querySelectorAll("section.chapter")) {
    chapter.hidden = !chapter.querySelector("article.result:not([hidden])");
  }
  const filtered = query || status.value;
  count.textContent = !filtered ? "" : shown === 0 ? "No result matches."
    : `${shown} of ${results.length} results`;
}

text.addEventListener("input", apply);
status.addEventListener("change", apply);
// the browser may restore the fields when the reader comes back
window.addEventListener("pageshow", apply);
// a link to a result shows it even when a filter hides it
window.addEventListener("hashchange", () => {
  const target = document.getElementById(decodeURIComponent(location.hash.slice(1)));
  if (target && target.closest("[hidden]")) {
    text.value = "";
    status.value = "";
    apply();
    target.scrollIntoView();
  }
});
